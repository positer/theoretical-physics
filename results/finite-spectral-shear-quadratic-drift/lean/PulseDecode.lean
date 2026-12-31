import PulseRaw

noncomputable section
namespace PulseLC
open PhaseLC RetainedLC SignedLC ClockLC
variable {A : Type*}

def readX (Y : Measured) (T : ℝ) (p : ℤ) (m : Mode) (l : ℤ) (c : Mode) :=
  -Complex.arg (curvature Y m l c)/(8*T*(p:ℝ))
def readRow (Y : Measured) (T : ℝ) (p : ℤ) (m : Mode) (l : ℤ) : Disp :=
  (readX Y T p m l (1,0),readX Y T p m l (0,1))
def decode (Y : Measured) (T : ℝ) (k p : ℤ) :=
  let X := mid (readRow Y T p (1,0) k) (readRow Y T p (1,0) (-k))
  let Yc := mid (readRow Y T p (0,1) k) (readRow Y T p (0,1) (-k))
  let u := diff k (readRow Y T p (1,0) k) (readRow Y T p (1,0) (-k))
  (X.1,X.2,Yc.2,inverseMetric X.1 X.2 Yc.2 u)

/-- Closure from the actual signed angular DFT of a common finite state, not
from postulated available phases. The marked chart uses (-π,π]; sufficient
for the strict margin convention. Coordinates and gains need not agree
between hardware channels. -/
theorem actual_three_frame_decoder (P : Device A) (D : Drift) (T : ℝ) (ht : 0<T)
    (k p : ℤ) (hk : k≠0) (hp : 0<p) (hj : 0<P.J) (det : P.a*P.d-P.b^2≠0)
    (hn : ∀ l ∈ ({k,-k}:Finset ℤ), narrow P l)
    (vis : ∀ m ∈ axes, ∀ l ∈ ({k,-k}:Finset ℤ), ∀ j ≤ 2, bg P T j m l ≠ 0)
    (hg : ∀ m ∈ axes, ∀ l ∈ ({k,-k}:Finset ℤ), ∀ c ∈ axes, ∃ g v, gainLaw D m l c g v)
    (branch : ∀ m ∈ axes, ∀ l ∈ ({k,-k}:Finset ℤ), ∀ c ∈ axes,
      -(8*T*(p:ℝ)*H P m l c) ∈ Set.Ioc (-Real.pi) Real.pi) :
    decode (raw P D T p) T k p = (P.a,P.b,P.d,P.h) := by
  let Z := raw P D T p
  change decode Z T k p = _
  have X : (1,0) ∈ axes := by simp [axes]
  have Y : (0,1) ∈ axes := by simp [axes]
  have hpR : (p:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hp)
  have htR := ne_of_gt ht
  have E (m : Mode) (hm : m ∈ axes) (l : ℤ) (hl : l ∈ ({k,-k}:Finset ℤ))
      (c : Mode) (hc : c ∈ axes) : readX Z T p m l c = H P m l c := by
    obtain ⟨g,v,law⟩ := hg m hm l hl c hc
    simp only [readX,Z,raw_curvature P D T p m l c hj (hn l hl) (vis m hm l hl) g v law,
      arg_cis (branch m hm l hl c hc),neg_neg]
    field_simp
  have R (m : Mode) (hm : m ∈ axes) (l : ℤ) (hl : l ∈ ({k,-k}:Finset ℤ)) :
      readRow Z T p m l = row P.a P.b P.d P.h m l := by
    rw [readRow,E m hm l hl _ X,E m hm l hl _ Y]; apply coordinate_reads
  simp only [decode,R _ X k (by simp),R _ X (-k) (by simp),R _ Y k (by simp),R _ Y (-k) (by simp),
    mid_recovers_column,(metric_axes P.a P.b P.d).1,(metric_axes P.a P.b P.d).2,
    diff_recovers_holonomy_image P.a P.b P.d P.h (1,0) k hk,inverse_metric_exact P.a P.b P.d P.h det]
end PulseLC
