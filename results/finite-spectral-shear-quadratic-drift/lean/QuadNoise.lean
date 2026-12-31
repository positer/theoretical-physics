import QuadRaw
noncomputable section
namespace QuadLC
open PhaseLC RetainedLC SignedLC ClockLC PulseLC
variable {A : Type*}

theorem pert_phase (z w : ℂ) (v η : ℝ) (hn : 0≤η) (hlt : η<v) (hz : v≤‖z‖)
    (hw : ‖w-z‖≤η) : ∃ t, |t|≤Real.arcsin (η/v) ∧ unit w = unit z * cis t := by
  obtain ⟨a,t,ha,hb,rfl⟩ := relative_polar z w v η hn hlt hz hw
  exact ⟨t,hb,by rw [unit_mul,unit_mul,unit_pos _ ha,unit_cis,mul_one]⟩

def bright (Z : Measured) (m : Mode) (l : ℤ) (c : Mode) (v : ℝ) :=
  ∀ j≤4,v≤‖Z j m l c‖ ∧ v≤‖Z j m l (0,0)‖
def noise (Z Y : Measured) (m : Mode) (l : ℤ) (c : Mode) (η : ℝ) :=
  ∀ j≤4, ‖Y j m l c-Z j m l c‖≤η ∧ ‖Y j m l (0,0)-Z j m l (0,0)‖≤η
theorem shared_lifts (Z Y : Measured) (m : Mode) (l : ℤ) (c : Mode)
    (v η : ℝ) (hn : 0≤η) (hlt : η<v) (br : bright Z m l c v) (no : noise Z Y m l c η) :
    ∃ e : ℕ → ℝ, ∀ j≤4, |e j|≤2*Real.arcsin (η/v) ∧
      R Y m l c j = R Z m l c j * cis (e j) := by
  have one (j : ℕ) : ∃ t : ℝ, j≤4 → |t|≤2*Real.arcsin (η/v) ∧
      R Y m l c j = R Z m l c j * cis t := by
    by_cases hj : j≤4
    · obtain ⟨a,ha,ea⟩ := pert_phase _ _ _ _ hn hlt (br j hj).1 (no j hj).1
      obtain ⟨b,hb,eb⟩ := pert_phase _ _ _ _ hn hlt (br j hj).2 (no j hj).2
      refine ⟨a-b,fun _ => ⟨?_,?_⟩⟩
      · obtain ⟨h1,h2⟩ := abs_le.mp ha; obtain ⟨h3,h4⟩ := abs_le.mp hb
        apply abs_le.mpr; constructor <;> linarith
      · simp only [R,rat,unit_div,ea,eb,← form_div]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
    · exact ⟨0,fun h => False.elim (hj h)⟩
  choose e he using one
  exact ⟨e,he⟩

theorem stencil_mul (z f : ℕ → ℂ) (r : ℕ) :
    stencil (fun j => z j * f j) r = stencil z r * stencil f r := by
  simp only [stencil,div_eq_mul_inv,mul_pow,mul_inv_rev,inv_pow]; ring

theorem joint_weights (e : ℕ → ℝ) (a : ℝ) (h : ∀ j≤4,|e j|≤2*a) :
    |delta e 0| ≤ 16*a ∧ |delta e 1| ≤ 16*a ∧ |delta e 0+3*delta e 1| ≤ 36*a := by
  have ⟨l0,u0⟩ := abs_le.mp (h 0 (by decide))
  have ⟨l1,u1⟩ := abs_le.mp (h 1 (by decide))
  have ⟨l2,u2⟩ := abs_le.mp (h 2 (by decide))
  have ⟨l3,u3⟩ := abs_le.mp (h 3 (by decide))
  have ⟨l4,u4⟩ := abs_le.mp (h 4 (by decide))
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;> norm_num [delta] <;> linarith

/-- Remove the branch of the fine channel using a *shared* displacement residue.
As a real-valued observable this is identical to the proper nearest lift divided by 3. -/
def readY (z : ℕ → ℂ) :=
  (stencil z 1).arg - (stencil z 0 * (stencil z 1)^3).arg/3
def estimate (Y : Measured) (T : ℝ) (p : ℤ) (m : Mode) (l : ℤ) (c : Mode) :=
  readY (R Y m l c) / (4*T*(p:ℝ))
theorem readY_eq (z : ℕ → ℂ) (y f c κ α : ℝ)
    (fine : stencil z 0 = cis (-3*y+f)) (coarse : stencil z 1 = cis (y+c))
    (margin : |y|≤Real.pi-κ) (hc : |c|≤16*α) (hκ : 16*α<κ)
    (joint : |f+3*c|≤36*α) (safe : 36*α<Real.pi) : readY z = y-f/3 := by
  have A : y+c ∈ Set.Ioc (-Real.pi) Real.pi := by
    have ⟨a,b⟩ := abs_le.mp margin; have ⟨d,e⟩ := abs_le.mp hc
    constructor <;> linarith
  have B : f+3*c ∈ Set.Ioc (-Real.pi) Real.pi := by
    have ⟨a,b⟩ := abs_le.mp joint; constructor <;> linarith
  rw [readY,fine,coarse,cube_cis,← cis_add,
      show -3*y+f+3*(y+c)=f+3*c by ring,arg_cis B,arg_cis A]; ring

theorem measured_scalar (P : Device A) (D : Drift) (T : ℝ) (ht : 0<T) (p : ℤ) (hp : 0<p)
    (m : Mode) (l : ℤ) (c : Mode) (hj : 0<P.J) (hn : narrow P l)
    (vis : ∀ j≤4, bg P T j m l ≠ 0) (a b d : ℝ) (law : relLaw D m l c a b d)
    (Y : Measured) (v η κ : ℝ) (he : 0≤η) (hlt : η<v)
    (br : bright (measure P D T p) m l c v) (no : noise (measure P D T p) Y m l c η)
    (margin : |4*T*(p:ℝ)*H P m l c|≤Real.pi-κ)
    (hκ : 16*Real.arcsin (η/v)<κ) (safe : 36*Real.arcsin (η/v)<Real.pi) :
    |estimate Y T p m l c - H P m l c| ≤ 4*Real.arcsin (η/v)/(3*T*(p:ℝ)) := by
  let y := 4*T*(p:ℝ)*H P m l c
  let z := R (measure P D T p) m l c
  obtain ⟨e,E⟩ := shared_lifts _ Y m l c v η he hlt br no
  have W := joint_weights e (Real.arcsin (η/v)) (fun j h => (E j h).1)
  obtain ⟨f0,c1⟩ := actual_pair P D T p m l c hj hn vis a b d law
  have con (r : ℕ) (hr : r≤1) :
      stencil (R Y m l c) r = stencil z r * cis (delta e r) := by
    rw [stencil_local _ (fun j => z j*cis (e j)) r hr (fun j h => (E j h).2),
        stencil_mul,stencil_angles]
  have F : stencil (R Y m l c) 0 = cis (-3*y+delta e 0) := by
    rw [con 0 (by decide),show stencil z 0 = _ from f0,← cis_add]; congr 1; dsimp [y]; ring
  have C : stencil (R Y m l c) 1 = cis (y+delta e 1) := by
    rw [con 1 (by decide),show stencil z 1 = _ from c1,← cis_add]; congr 1; dsimp [y]; ring
  have G := readY_eq _ y _ _ κ _ F C margin W.2.1 hκ W.2.2 safe
  have hpr : 0<(p:ℝ) := by exact_mod_cast hp
  rw [estimate,G]
  have alg : (y-delta e 0/3)/(4*T*(p:ℝ))-H P m l c = -delta e 0/(12*T*(p:ℝ)) := by
    dsimp [y]; field_simp; ring
  rw [alg,abs_div,abs_neg,abs_of_pos (by positivity : 0<12*T*(p:ℝ)),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right W.1 (by positivity : 0≤3*T*(p:ℝ))]
end QuadLC
