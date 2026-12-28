import Flat
namespace Nielsen.TensorInput
open Matrix Finset Nielsen.Discriminate Nielsen.Operational
open scoped Matrix ComplexOrder
variable {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    [DecidableEq ι] [DecidableEq α] [DecidableEq β]
theorem gram_unit_left (Q : Matrix α ι ℂ) (L : Matrix ι α ℂ) (hl:L*Q=1) :
    IsUnit (Qᴴ*Q).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  have hz : (Qᴴ*Q)*ᵥ(x-y)=0 := by rw [Matrix.mulVec_sub,h,sub_self]
  have e := (Matrix.conjTranspose_mul_self_mulVec_eq_zero Q (x-y)).mp hz
  have e' := congrArg L.mulVec e
  rw [Matrix.mulVec_mulVec,hl,Matrix.one_mulVec,Matrix.mulVec_zero] at e'
  exact sub_eq_zero.mp e'
/-- Tensor-product alphabet for arbitrary *actual* finite input-space row dimensions.
Taking a subset of distinct input pairs preserves a left inverse. -/
theorem two_dual (T : Matrix α ι ℂ) (L : Matrix ι α ℂ) (hL : L*T=1)
    (u v : β→ι) (inj : Function.Injective (fun i => (u i,v i))) :
    let Q : Matrix (α×α) β ℂ := fun x k => T x.1 (u k)*T x.2 (v k)
    let R : Matrix β (α×α) ℂ := fun k x => L (u k) x.1*L (v k) x.2
    R*Q=1 := by
  dsimp only; ext i j
  have fact : ∑ p : α×α, L (u i) p.1 * L (v i) p.2 * (T p.1 (u j) * T p.2 (v j)) =
      (L*T) (u i) (u j) * (L*T) (v i) (v j) := by
    simp only [Fintype.sum_prod_type, Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _; ring
  change (∑ p : α×α, L (u i) p.1 * L (v i) p.2 * (T p.1 (u j) * T p.2 (v j))) = _
  rw [fact,hL]
  by_cases e:i=j
  · subst j; simp
  · by_cases hu:u i=u j <;> by_cases hv:v i=v j
    · exact (e (inj (Prod.ext hu hv))).elim
    all_goals simp_all [Matrix.one_apply]
theorem factor_two (T : Matrix α ι ℂ) (u v : β→ι) (i j:β) :
    let Q : Matrix (α×α) β ℂ := fun x k => T x.1 (u k)*T x.2 (v k)
    (Qᴴ*Q) i j=(Tᴴ*T) (u i) (u j)*(Tᴴ*T) (v i) (v j) := by
  change (∑ p : α×α, star (T p.1 (u i)*T p.2 (v i)) * (T p.1 (u j)*T p.2 (v j))) = _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_mul',
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _; ring
#print axioms gram_unit_left
#print axioms two_dual
#print axioms factor_two
variable {γ : Type*} [Fintype γ]
def append (S : Matrix γ β ℂ) (T : Matrix α ι ℂ) (u : β→ι) : Matrix (γ×α) β ℂ :=
  fun x i => S x.1 i * T x.2 (u i)
def appendL (R : Matrix β γ ℂ) (L : Matrix ι α ℂ) (u : β→ι) : Matrix β (γ×α) ℂ :=
  fun i x => R i x.1 * L (u i) x.2
theorem append_dual (S : Matrix γ β ℂ) (T : Matrix α ι ℂ) (u : β→ι)
    (R : Matrix β γ ℂ) (L : Matrix ι α ℂ) (hR : R*S=1) (hL : L*T=1) :
    appendL R L u * append S T u=1 := by
  ext i j
  have fact : (appendL R L u * append S T u) i j = (R*S) i j * (L*T) (u i) (u j) := by
    simp only [Matrix.mul_apply,appendL,append,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _; ring
  rw [fact,hR,hL]; by_cases hh:i=j <;> simp [Matrix.one_apply,hh]
theorem append_factor (S : Matrix γ β ℂ) (T : Matrix α ι ℂ) (u : β→ι) (i j:β) :
    ((append S T u)ᴴ*(append S T u)) i j = (Sᴴ*S) i j*(Tᴴ*T) (u i) (u j) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, append, star_mul',
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _; ring
#print axioms append_dual
#print axioms append_factor
end Nielsen.TensorInput
