import ClockGaugeRaw

noncomputable section
namespace PulseLC
open PhaseLC RetainedLC SignedLC ClockLC
variable {A : Type*}

/-- One finite common source across all controls/frames; a single rotated detector. -/
structure Device (A : Type*) where
  s : Finset (Basis A)
  ρ : State s
  n : A → ℤ
  rad : A → ℝ
  a : ℝ
  b : ℝ
  d : ℝ
  h : Disp
  σ : ℝ
  J : ℕ
  W : Mask A

/-- c indexes FIXED hardware, not the signed control. The zero hardware index
is the simultaneous reference. Velocities are per frame (equivalent to
per-unit-time velocities at T>0). Gains may vary, with relative constraint below. -/
structure Drift where
  o : Mode → Disp
  v : Mode → Disp
  α : Mode → ℝ
  ω : Mode → ℝ
  g : ℕ → Table

def org (D : Drift) (j : ℕ) (c : Mode) : Disp :=
  ((D.o c).1+(j:ℝ)*(D.v c).1,(D.o c).2+(j:ℝ)*(D.v c).2)
def ang (D : Drift) (j : ℕ) (c : Mode) : ℝ := D.α c+(j:ℝ)*D.ω c

def sgn (j : ℕ) : ℤ := if j=1 then -1 else 1
def raw (P : Device A) (D : Drift) (T : ℝ) (p : ℤ) (j : ℕ) (m : Mode) (l : ℤ) (c : Mode) : ℂ :=
  physical P.s P.ρ P.n P.rad P.a P.b P.d P.h P.σ P.J P.W
    (fun _ => org D j c) (fun _ => ang D j c) (fun _ _ _ => D.g j m l c)
    ((j:ℝ)*T) m l (boost (sgn j*p) c)
def bg (P : Device A) (T : ℝ) (j : ℕ) (m : Mode) (l : ℤ) :=
  base P.s P.ρ P.n P.rad P.a P.b P.d P.h P.σ P.J P.W ((j:ℝ)*T) m l

def originPhase (O : Mode → Disp) (θ : Mode → ℝ) (m : Mode) (l : ℤ) (c : Mode) : ℝ :=
  dotDisp m (O c)-(l:ℝ)*θ c

theorem drift_affine (D : Drift) (j : ℕ) (m : Mode) (l : ℤ) (c : Mode) :
    originPhase (org D j) (ang D j) m l c =
      originPhase D.o D.α m l c+(j:ℝ)*originPhase D.v D.ω m l c := by
  simp only [originPhase,org,ang,dotDisp]; ring

def H (P : Device A) (m : Mode) (l : ℤ) (c : Mode) := dotDisp c (row P.a P.b P.d P.h m l)
def narrow (P : Device A) (l : ℤ) := ∀ x ∈ P.s, ∀ z ∈ P.s, |l+(P.n z.1-P.n x.1)| < (P.J:ℤ)

theorem raw_factor (P : Device A) (D : Drift) (T : ℝ) (p : ℤ)
    (j : ℕ) (m : Mode) (l : ℤ) (c : Mode) (hj : 0<P.J) (hn : narrow P l) :
    raw P D T p j m l c =
      bg P T j m l * D.g j m l c *
      cis (originPhase D.o D.α m l c+(j:ℝ)*originPhase D.v D.ω m l c -
          2*(j:ℝ)*T*(sgn j:ℝ)*(p:ℝ)*H P m l c) := by
  rw [raw, physical_cov P.s P.ρ P.n P.rad P.a P.b P.d P.h P.σ P.J hj P.W _ _ _ _ _ _ _ hn]
  simp only [calibration,dot_boost,Int.cast_mul,bg,H]
  rw [← drift_affine D j m l c]
  rw [show originPhase (org D j) (ang D j) m l c -
        2 * (j:ℝ) * T * (sgn j:ℝ) * (p:ℝ) * dotDisp c (row P.a P.b P.d P.h m l) =
      originPhase (org D j) (ang D j) m l c +
        (-(2*((j:ℝ)*T)*(((sgn j:ℝ)*(p:ℝ))*dotDisp c (row P.a P.b P.d P.h m l)))) by ring,
      cis_add]
  unfold originPhase
  ring

theorem sample_ratio (A₀ g z : ℂ) (x y : ℝ) (ha : A₀≠0) (hz : z≠0) :
    A₀*g*cis x / (A₀*z*cis y) = (g/z)*cis (x-y) := by
  have hc : cis (x-y)*cis y = cis x := by rw [← cis_add,sub_add_cancel]
  field_simp
  rw [← hc]; ring

def gainLaw (D : Drift) (m : Mode) (l : ℤ) (c : Mode) (g v : ℂ) :=
  g ≠ 0 ∧ v ≠ 0 ∧ ∀ j ≤ 2, D.g j m l (0,0) ≠ 0 ∧ D.g j m l c / D.g j m l (0,0) = g*v^j

def deltaPhase (O : Mode → Disp) (θ : Mode → ℝ) (m : Mode) (l : ℤ) (c : Mode) :=
  originPhase O θ m l c - originPhase O θ m l (0,0)

abbrev Measured := ℕ → Table
def rat (Y : Measured) (j : ℕ) (m : Mode) (l : ℤ) (c : Mode) := Y j m l c / Y j m l (0,0)
def curvature (Y : Measured) (m : Mode) (l : ℤ) (c : Mode) :=
  rat Y 0 m l c * rat Y 2 m l c / (rat Y 1 m l c)^2

theorem raw_ratio (P : Device A) (D : Drift) (T : ℝ) (p : ℤ) (j : ℕ) (hj2 : j ≤ 2)
    (m : Mode) (l : ℤ) (c : Mode) (hj : 0<P.J) (hn : narrow P l)
    (vis : bg P T j m l ≠ 0) (g v : ℂ) (hg : gainLaw D m l c g v) :
    rat (raw P D T p) j m l c = (g*v^j) *
      cis (deltaPhase D.o D.α m l c + (j:ℝ)*deltaPhase D.v D.ω m l c -
        2*(j:ℝ)*T*(sgn j:ℝ)*(p:ℝ)*H P m l c) := by
  rw [rat,raw_factor P D T p j m l c hj hn,raw_factor P D T p j m l (0,0) hj hn,
    sample_ratio _ _ _ _ _ vis (hg.2.2 j hj2).1,(hg.2.2 j hj2).2]
  congr 2
  have H0 : H P m l (0,0) = 0 := by simp [H,dotDisp]
  rw [H0]
  unfold deltaPhase
  ring

theorem three_phase (g v : ℂ) (hg : g ≠ 0) (hv : v ≠ 0) (a b x : ℝ) :
    (g*cis a)*(g*v^2*cis (a+2*b-4*x))/(g*v*cis (a+b+2*x))^2 = cis (-8*x) := by
  apply (div_eq_iff (by simp [hg,hv])).2
  have E : cis a * cis (a+2*b-4*x) = cis (-8*x) * (cis (a+b+2*x))^2 := by
    rw [pow_two,← cis_add,← cis_add,← cis_add]; congr 1; ring
  calc
    _ = (g^2*v^2)*(cis a * cis (a+2*b-4*x)) := by ring
    _ = _ := by rw [E]; ring

theorem raw_curvature (P : Device A) (D : Drift) (T : ℝ) (p : ℤ)
    (m : Mode) (l : ℤ) (c : Mode) (hj : 0<P.J) (hn : narrow P l)
    (vis : ∀ j ≤ 2, bg P T j m l ≠ 0) (g v : ℂ) (hg : gainLaw D m l c g v) :
    curvature (raw P D T p) m l c = cis (-(8*T*(p:ℝ)*H P m l c)) := by
  let A0 := deltaPhase D.o D.α m l c
  let B0 := deltaPhase D.v D.ω m l c
  let x := T*(p:ℝ)*H P m l c
  simp only [curvature,raw_ratio P D T p 0 (by decide) m l c hj hn (vis 0 (by decide)) g v hg,
    raw_ratio P D T p 1 (by decide) m l c hj hn (vis 1 (by decide)) g v hg,
    raw_ratio P D T p 2 (by decide) m l c hj hn (vis 2 (by decide)) g v hg]
  convert three_phase g v hg.1 hg.2.1 A0 B0 x using 1 <;>
    dsimp [A0,B0,x,sgn] <;> norm_num <;> ring_nf
end PulseLC
