import Physical
namespace Nielsen.Operational
open Matrix Nielsen.Discriminate
open scoped Matrix ComplexOrder
variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
theorem born_nonneg (Q : Matrix α ι ℂ) (p : ι → ℝ) (hq : Achieves Q p) (i : ι) :
    0 ≤ p i := by
  obtain ⟨E,_,hE,_,_,hread⟩ := hq
  have hh := (hE i).dotProduct_mulVec_nonneg (Q.col i)
  rw [hread] at hh
  simpa using hh

end Nielsen.Operational
