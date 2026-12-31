import PulseNoiseEndpoint
noncomputable section
namespace QuadLC
open PhaseLC RetainedLC SignedLC ClockLC PulseLC
variable {A : Type*}

/-- Quadratic origins and detector angle in the fixed hardware frame. -/
structure Drift extends PulseLC.Drift where
  acc : Mode → Disp
  β : Mode → ℝ

def qorg (D : Drift) (j : ℕ) (c : Mode) : Disp :=
  ((org D.toDrift j c).1+(j:ℝ)^2*(D.acc c).1,
   (org D.toDrift j c).2+(j:ℝ)^2*(D.acc c).2)
def qang (D : Drift) (j : ℕ) (c : Mode) : ℝ := ang D.toDrift j c+(j:ℝ)^2*D.β c
def pol (a b d t : ℝ) := a+t*b+t^2*d
theorem origin_polynomial (D : Drift) (j : ℕ) (m : Mode) (l : ℤ) (c : Mode) :
    originPhase (qorg D j) (qang D j) m l c =
    pol (originPhase D.o D.α m l c) (originPhase D.v D.ω m l c)
      (originPhase D.acc D.β m l c) j := by
  simp [originPhase,qorg,qang,org,ang,dotDisp,pol]; ring

/-- The chosen signs of the five frames. -/
def sign (j : ℕ) : ℤ := if j ≤ 1 then 1 else -1
def measure (P : Device A) (D : Drift) (T : ℝ) (p : ℤ) (j : ℕ) (m : Mode) (l : ℤ) (c : Mode) : ℂ :=
  physical P.s P.ρ P.n P.rad P.a P.b P.d P.h P.σ P.J P.W
    (fun _ => qorg D j c) (fun _ => qang D j c) (fun _ _ _ => D.g j m l c)
    ((j:ℝ)*T) m l (boost (sign j*p) c)

theorem physical_factor (P : Device A) (D : Drift) (T : ℝ) (p : ℤ)
    (j : ℕ) (m : Mode) (l : ℤ) (c : Mode) (hj : 0<P.J) (hn : narrow P l) :
    measure P D T p j m l c = bg P T j m l * D.g j m l c *
      cis (originPhase (qorg D j) (qang D j) m l c -
          (j:ℝ)*(sign j:ℝ)*(2*T*(p:ℝ)*H P m l c)) := by
  rw [measure, physical_cov P.s P.ρ P.n P.rad P.a P.b P.d P.h P.σ P.J hj P.W _ _ _ _ _ _ _ hn]
  simp only [calibration,dot_boost,Int.cast_mul,bg,H]
  rw [show originPhase (qorg D j) (qang D j) m l c -
      (j:ℝ)*(sign j:ℝ)*(2*T*(p:ℝ)*dotDisp c (row P.a P.b P.d P.h m l)) =
      originPhase (qorg D j) (qang D j) m l c +
      (-(2*((j:ℝ)*T)*(((sign j:ℝ)*(p:ℝ))*dotDisp c (row P.a P.b P.d P.h m l)))) by ring,
      cis_add]
  unfold originPhase
  ring

/-- Ratio is normalized after measuring two complex amplitudes. Arbitrary positive gains
may vary separately in every channel and frame. -/
def unit (z : ℂ) := z / (‖z‖:ℂ)
theorem unit_mul (z w : ℂ) : unit (z*w) = unit z * unit w := by
  simp only [unit,norm_mul,Complex.ofReal_mul]; ring
theorem unit_div (z w : ℂ) : unit (z/w) = unit z / unit w := by
  simp only [unit,norm_div,Complex.ofReal_div]; simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]; ring
theorem unit_cis (a : ℝ) : unit (cis a) = cis a := by simp [unit]
theorem unit_pos (a : ℝ) (ha : 0<a) : unit (a:ℂ) = 1 := by
  simp [unit,Real.norm_eq_abs,abs_of_pos ha,ne_of_gt ha]
def R (Y : Measured) (m : Mode) (l : ℤ) (c : Mode) (j : ℕ) :=
  unit (rat Y j m l c)

def relLaw (D : Drift) (m : Mode) (l : ℤ) (c : Mode) (a b d : ℝ) :=
  ∀ j ≤ 4, D.g j m l (0,0) ≠ 0 ∧
    unit (D.g j m l c / D.g j m l (0,0)) = cis (pol a b d j)
def traj (a b d x : ℝ) (j : ℕ) := pol a b d j - (j:ℝ)*(sign j:ℝ)*x

theorem device_phase (P : Device A) (D : Drift) (T : ℝ) (p : ℤ) (j : ℕ) (j4 : j≤4)
    (m : Mode) (l : ℤ) (c : Mode) (hj : 0<P.J) (hn : narrow P l)
    (vis : bg P T j m l ≠ 0) (a b d : ℝ) (law : relLaw D m l c a b d) :
    R (measure P D T p) m l c j =
      cis (traj (a+deltaPhase D.o D.α m l c) (b+deltaPhase D.v D.ω m l c)
        (d+deltaPhase D.acc D.β m l c) (2*T*(p:ℝ)*H P m l c) j) := by
  rw [R,rat,physical_factor P D T p j m l c hj hn,
    physical_factor P D T p j m l (0,0) hj hn,
    sample_ratio _ _ _ _ _ vis (law j j4).1,unit_mul,(law j j4).2,unit_cis,← cis_add]
  have h0 : H P m l (0,0) = 0 := by simp [H,dotDisp]
  rw [h0,origin_polynomial,origin_polynomial]
  congr 1
  unfold traj pol deltaPhase
  ring

/-- Third difference as a multiplicative observable. -/
def stencil (z : ℕ → ℂ) (r : ℕ) := (z (r+1))^3*z (r+3)/(z r*(z (r+2))^3)
def delta (e : ℕ → ℝ) (r : ℕ) := 3*e (r+1)+e (r+3)-e r-3*e (r+2)
theorem cube_cis (t : ℝ) : (cis t)^3 = cis (3*t) := by
  rw [pow_succ,form_sq,← cis_add]; congr 1; ring
theorem stencil_angles (e : ℕ → ℝ) (r : ℕ) :
    stencil (fun j => cis (e j)) r = cis (delta e r) := by
  simp only [stencil,delta,cube_cis,← cis_add,form_div]; congr 1; ring
theorem response (a b d x : ℝ) :
    delta (traj a b d x) 0 = -6*x ∧ delta (traj a b d x) 1 = 2*x := by
  norm_num [delta,traj,pol,sign] <;> constructor <;> ring
theorem stencil_local (z v : ℕ → ℂ) (r : ℕ) (hr : r≤1) (hv : ∀ j≤4,z j=v j) :
    stencil z r=stencil v r := by
  simp only [stencil,hv r (by omega),hv (r+1) (by omega),hv (r+2) (by omega),hv (r+3) (by omega)]
theorem actual_pair (P : Device A) (D : Drift) (T : ℝ) (p : ℤ)
    (m : Mode) (l : ℤ) (c : Mode) (hj : 0<P.J) (hn : narrow P l)
    (vis : ∀ j≤4, bg P T j m l ≠ 0) (a b d : ℝ) (law : relLaw D m l c a b d) :
    let z := R (measure P D T p) m l c
    let x := 2*T*(p:ℝ)*H P m l c
    stencil z 0 = cis (-6*x) ∧ stencil z 1 = cis (2*x) := by
  let f := traj (a+deltaPhase D.o D.α m l c) (b+deltaPhase D.v D.ω m l c)
      (d+deltaPhase D.acc D.β m l c) (2*T*(p:ℝ)*H P m l c)
  have hf (j : ℕ) (hj4 : j≤4) : R (measure P D T p) m l c j = cis (f j) :=
    device_phase P D T p j hj4 m l c hj hn (vis j hj4) a b d law
  dsimp only
  rw [stencil_local _ _ 0 (by decide) hf,stencil_local _ _ 1 (by decide) hf,
    stencil_angles,stencil_angles]
  exact ⟨congrArg cis (response ..).1,congrArg cis (response ..).2⟩
end QuadLC
