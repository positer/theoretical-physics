import FW.Paths
set_option autoImplicit false
noncomputable section
open Complex
namespace FW
variable {S O:Type*} [Fintype S] [Fintype O]
structure Effect (S O:Type*) [Fintype S] [Fintype O] where
  K : (S→ℂ) →ₗ[ℂ] (O→ℂ)
  contract : ∀ x,energy (K x) ≤ energy x
def outcome (E:Effect S O) (x:S→ℂ) := energy (E.K x)
theorem read_bounds (E:Effect S O) (x:S→ℂ) (h:energy x=1) :
    0≤outcome E x ∧ outcome E x≤1 := ⟨energy_nn _,by simpa [outcome,h] using E.contract x⟩
theorem zero_of_energy (x:S→ℂ) (h:energy x=0) : x=0 := by
  funext i; exact normSq_eq_zero.mp (le_antisymm (h ▸ coord_bound x i) (normSq_nonneg _))
theorem residual (a b:S→ℂ) (s:ℂ) : energy (a-s • b)=energy a+normSq s*energy b-2*(s*ip a b).re := by
  unfold energy ip
  rw [Finset.mul_sum,Finset.mul_sum, Complex.re_sum, Finset.mul_sum, ←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,normSq_apply,sub_re,sub_im,mul_re,mul_im,star_def,conj_re,conj_im]
  ring
theorem extremes_orthogonal (E:Effect S O) (a b:S→ℂ) (ha:energy a=1) (hb:energy b=1)
    (hA:outcome E a=1) (hB:outcome E b=0) : ip a b=0 := by
  let s:= star (ip a b)
  have h := E.contract (a-s • b)
  rw [map_sub,map_smul,zero_of_energy _ hB,smul_zero,sub_zero,
      residual,ha,hb] at h
  change energy (E.K a)=1 at hA
  rw [hA] at h
  have h1 : normSq s=normSq (ip a b) := by simp [s]
  have h2 : (s*ip a b).re=normSq (ip a b) := by
    change ((starRingEnd ℂ) (ip a b) * ip a b).re = _
    rw [← Complex.normSq_eq_conj_mul_self]; rfl
  rw [h1,h2] at h
  exact normSq_eq_zero.mp (le_antisymm (by linarith) (normSq_nonneg _))
def average (E:Effect S O) (a b:S→ℂ) := (3*outcome E a+2*outcome E b)/5
theorem average_perfect (E:Effect S O) (a b c d:S→ℂ)
    (ha:energy a=1) (hb:energy b=1) (hc:energy c=1) (hd:energy d=1)
    (h:average E a b-average E c d=1) :
    ip a c=0 ∧ ip a d=0 ∧ ip b c=0 ∧ ip b d=0 := by
  obtain ⟨aL,aH⟩:=read_bounds E a ha; obtain ⟨bL,bH⟩:=read_bounds E b hb
  obtain ⟨cL,cH⟩:=read_bounds E c hc; obtain ⟨dL,dH⟩:=read_bounds E d hd
  unfold average at h
  have aa:outcome E a=1 := by linarith
  have bb:outcome E b=1 := by linarith
  have cc:outcome E c=0 := by linarith
  have dd:outcome E d=0 := by linarith
  exact ⟨extremes_orthogonal _ _ _ ha hc aa cc,extremes_orthogonal _ _ _ ha hd aa dd,
         extremes_orthogonal _ _ _ hb hc bb cc,extremes_orthogonal _ _ _ hb hd bb dd⟩
def testVector (x:S→ℂ) (hx:energy x=1) : Effect S Unit where
  K := {toFun := fun y _=>ip x y
        map_add' := by intro y v; funext; simp [ip,mul_add,Finset.sum_add_distrib]
        map_smul' := by intro c y; funext; simp [ip,smul_eq_mul,Finset.mul_sum,mul_left_comm]}
  contract y := by simpa [energy,ip,project] using (project_probability x y hx).2
theorem test_prob (x y:S→ℂ) (h:energy x=1) : outcome (testVector x h) y=project x y := by simp [outcome,testVector,project,energy]
end FW
