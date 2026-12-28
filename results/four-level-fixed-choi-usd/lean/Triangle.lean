import LoopPaper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
namespace Nielsen.Triangle
open Matrix Finset Nielsen.Discriminate Nielsen.Cyclic
open scoped Matrix ComplexOrder
theorem starunit {x:ℂ} (h:‖x‖=1) : star x*x=1 := by
  rw [mul_comm]; change x*(starRingEnd ℂ) x=1
  rw [Complex.mul_conj',h]; norm_num
/-- Exact phase convention on the oriented triangle, including an orthogonal parent. -/
theorem gauge (a b c:ℂ) (hb:‖b‖=‖a‖) (hc:‖c‖=‖a‖) :
  ∃ z u v:ℂ, z^3=a*b*c ∧ ‖z‖=‖a‖ ∧ ‖u‖=1 ∧ ‖v‖=1 ∧
    a*u=z ∧ star u * b*v=z ∧ star v*c=z := by
  by_cases h:a=0
  · have b0:b=0 := norm_eq_zero.mp (by simpa [h] using hb)
    have c0:c=0 := norm_eq_zero.mp (by simpa [h] using hc)
    exact ⟨0,1,1,by simp [h,b0,c0]⟩
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have b0:b≠0 := fun x => hn (by simpa [x] using hb.symm)
  let z:ℂ := (a*b*c)^((3:ℂ)⁻¹)
  have hz : z^3=a*b*c := Complex.cpow_nat_inv_pow _ (by decide)
  have hzn : ‖z‖=‖a‖ := by
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (3:ℕ)≠0)).mp
    simpa [norm_pow,norm_mul,hb,hc,pow_succ] using congrArg norm hz
  let u:=z/a
  let v:=z^2/(a*b)
  have hu:‖u‖=1 := by simp [u,norm_div,hzn,hn]
  have hv:‖v‖=1 := by simp [v,norm_div,norm_pow,norm_mul,hzn,hb,pow_two,hn]
  refine ⟨z,u,v,hz,hzn,hu,hv,?_,?_,?_⟩
  · dsimp [u]; field_simp
  · have hh:b*v=z*u := by dsimp [v,u]; field_simp <;> ring
    calc star u*b*v = (star u*u)*z := by rw [mul_assoc,hh]; ring
         _ = _ := by rw [starunit hu,one_mul]
  · have hh:c=z*v := by dsimp [v]; field_simp; linear_combination -hz
    rw [hh]; calc star v*(z*v)=(star v*v)*z := by ring
                  _=_ := by rw [starunit hv,one_mul]
variable {α ι:Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
def rephase (T:Matrix α ι ℂ) (u:ι→ℂ) : Matrix α ι ℂ := fun x i => u i * T x i
theorem born_gauge (T:Matrix α ι ℂ) (u:ι→ℂ) (h:∀ i, ‖u i‖=1) (p:ι→ℝ) :
    Achieves (rephase T u) p ↔ Achieves T p := by
  have e (E:Matrix α α ℂ) (i:ι) :
      star ((rephase T u).col i) ⬝ᵥ E *ᵥ (rephase T u).col i =
        star (T.col i) ⬝ᵥ E *ᵥ T.col i := by
    have col : (rephase T u).col i=u i • T.col i := rfl
    rw [col,Matrix.mulVec_smul,star_smul,dotProduct_smul,smul_dotProduct,smul_smul,smul_eq_mul]
    rw [mul_comm (u i) (star (u i)),starunit (h i),one_mul]
  simp only [Achieves,e]
theorem gram_gauge (T:Matrix α ι ℂ) (u:ι→ℂ) (i j:ι) :
   ((rephase T u)ᴴ*rephase T u) i j = star (u i) * (Tᴴ*T) i j * u j := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,rephase,star_mul',Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl; intro k _; ring
#print axioms gram_gauge
#print axioms gauge
#print axioms born_gauge
end Nielsen.Triangle
