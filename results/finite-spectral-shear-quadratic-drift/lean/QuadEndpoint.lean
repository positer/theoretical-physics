import QuadMatrix
import QuadNoise
noncomputable section
namespace QuadLC
open PhaseLC RetainedLC SignedLC ClockLC PulseLC
variable {A : Type*}
abbrev Reads := Mode → ℤ → Mode → ℝ
def av (f : Reads) (k : ℤ) (m c : Mode) := (f m k c+f m (-k) c)/2
def As (f : Reads) (k : ℤ) := av f k (1,0) (1,0)
def Bs (f : Reads) (k : ℤ) := (av f k (1,0) (0,1)+av f k (0,1) (1,0))/2
def Ds (f : Reads) (k : ℤ) := av f k (0,1) (0,1)
/-- Single fixed spatial index, both hardware channels. -/
def Us (f : Reads) (k : ℤ) : Disp :=
  ((f (1,0) (-k) (1,0)-f (1,0) k (1,0))/(2*(k:ℝ)),
   (f (1,0) (-k) (0,1)-f (1,0) k (0,1))/(2*(k:ℝ)))
def hol (f : Reads) (k : ℤ) := inverseMetric (As f k) (Bs f k) (Ds f k) (Us f k)
def closedBound (P : Device A) (f : Reads) (k : ℤ) (lam δ : ℝ) :=
  As f k*Ds f k-(Bs f k)^2≠0 ∧
    mag (hol f k-P.h)≤(Real.sqrt 2*δ/(k:ℝ)+2*δ*mag P.h)/(lam-2*δ)

def axesSide (k : ℤ) (pred : Mode→ℤ→Mode→Prop) :=
  ∀ m ∈ axes, ∀ l ∈ ({k,-k}:Finset ℤ), ∀ c ∈ axes, pred m l c

theorem geometry (P : Device A) (f : Reads) (k : ℤ) (hk : 0<k) (lam δ : ℝ)
    (positive : lower P.a P.b P.d lam) (gate : 2*δ<lam)
    (err : axesSide k (fun m l c => |f m l c - H P m l c|≤δ)) :
    closedBound P f k lam δ := by
  have X : (1,0) ∈ axes := by simp [axes]
  have Y : (0,1) ∈ axes := by simp [axes]
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  have AK (m : Mode) (hm : m∈axes) (c : Mode) (hc : c∈axes) :
      |av f k m c-dotDisp c (metric P.a P.b P.d (torVec m))|≤δ := by
    have mx := mid_noise _ _ _ _ _ (err m hm k (by simp) c hc) (err m hm (-k) (by simp) c hc)
    have id : (H P m k c + H P m (-k) c)/2 = dotDisp c (metric P.a P.b P.d (torVec m)) := by
      simp only [H,row,dotDisp,Int.cast_neg]; ring
    simpa only [av,id] using mx
  have DU (c : Mode) (hc : c∈axes) :
      |(f (1,0) (-k) c - f (1,0) k c)/(2*(k:ℝ))-dotDisp c (metric P.a P.b P.d P.h)|≤δ/(k:ℝ) := by
    have D := diff_noise _ _ _ _ _ _ (ne_of_gt hkR)
       (err (1,0) X k (by simp) c hc) (err (1,0) X (-k) (by simp) c hc)
    have id : (H P (1,0) (-k) c-H P (1,0) k c)/(2*(k:ℝ))=dotDisp c (metric P.a P.b P.d P.h) := by
      simp only [H,row,dotDisp,Int.cast_neg]; field_simp; ring
    simpa only [id,abs_of_pos hkR] using D
  have aa : |As f k-P.a|≤δ := by simpa [As,dotDisp,metric,torVec] using AK (1,0) X (1,0) X
  have b1 : |av f k (1,0) (0,1)-P.b|≤δ := by simpa [dotDisp,metric,torVec] using AK (1,0) X (0,1) Y
  have b2 : |av f k (0,1) (1,0)-P.b|≤δ := by simpa [dotDisp,metric,torVec] using AK (0,1) Y (1,0) X
  have bb : |Bs f k-P.b|≤δ := by
    simpa only [Bs,show (P.b+P.b)/2=P.b by ring] using mid_noise _ _ _ _ _ b1 b2
  have dd : |Ds f k-P.d|≤δ := by simpa [Ds,dotDisp,metric,torVec] using AK (0,1) Y (0,1) Y
  exact actual_matrix_inverse _ _ _ _ _ _ _ _ _ P.h _ hkR gate positive aa bb dd
    (by simpa [Us,dotDisp] using DU _ X) (by simpa [Us,dotDisp] using DU _ Y)

/-- Direct closure of the prior three-frame affine raw-noise instrument into h. -/
theorem affine_h (P : Device A) (D : PulseLC.Drift) (T : ℝ) (ht : 0<T) (k p : ℤ)
    (hk : 0<k) (hp : 0<p) (hj : 0<P.J) (v η κ lam : ℝ) (he : 0≤η) (hlt : η<v)
    (Y : Measured) (hκ : 8*Real.arcsin (η/v)<κ)
    (prior : lower P.a P.b P.d lam) (gate : 2*(Real.arcsin (η/v)/(T*(p:ℝ)))<lam)
    (cal : axesSide k (fun m l c => narrow P l ∧ (∀ j≤2,bg P T j m l ≠ 0) ∧
      (∃ g w,gainLaw D m l c g w) ∧
      sixAll (fun z => v≤‖z‖) (pick (PulseLC.raw P D T p) m l c) ∧
      sixPair (fun z y => ‖y-z‖≤η) (pick (PulseLC.raw P D T p) m l c) (pick Y m l c) ∧
      |-(8*T*(p:ℝ)*H P m l c)|≤Real.pi-κ)) :
    closedBound P (readX Y T p) k lam (Real.arcsin (η/v)/(T*(p:ℝ))) := by
  apply geometry _ _ _ hk _ _ prior gate
  intro m hm l hl c hc
  obtain ⟨hn,vis,⟨g,w,law⟩,br,no,margin⟩ := cal m hm l hl c hc
  exact actual_noisy_readX P D Y T ht p hp m l c hj hn vis g w law κ v η he hlt br no margin hκ

/-- Five-frame endpoint from actual finite Fourier measurements with ten shared raw entries per
scalar, not an input error bound on G/u/h nor a postulated normalized phase. -/
theorem five_frame_h (P : Device A) (D : Drift) (T : ℝ) (ht : 0<T) (k p : ℤ)
    (hk : 0<k) (hp : 0<p) (hj : 0<P.J) (v η κ lam : ℝ) (he : 0≤η) (hlt : η<v)
    (Y : Measured) (hκ : 16*Real.arcsin (η/v)<κ) (safe : 36*Real.arcsin (η/v)<Real.pi)
    (prior : lower P.a P.b P.d lam) (gate : 2*(4*Real.arcsin (η/v)/(3*T*(p:ℝ)))<lam)
    (cal : axesSide k (fun m l c => narrow P l ∧ (∀ j≤4,bg P T j m l ≠ 0) ∧
      (∃ a b d,relLaw D m l c a b d) ∧ bright (measure P D T p) m l c v ∧
      noise (measure P D T p) Y m l c η ∧ |4*T*(p:ℝ)*H P m l c|≤Real.pi-κ)) :
    closedBound P (estimate Y T p) k lam (4*Real.arcsin (η/v)/(3*T*(p:ℝ))) := by
  apply geometry _ _ _ hk _ _ prior gate
  intro m hm l hl c hc
  obtain ⟨hn,vis,⟨a,b,d,law⟩,br,no,margin⟩ := cal m hm l hl c hc
  exact measured_scalar P D T ht p hp m l c hj hn vis a b d law Y v η κ he hlt br no margin hκ safe
end QuadLC
