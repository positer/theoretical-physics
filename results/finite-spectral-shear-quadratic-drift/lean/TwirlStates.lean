import TwirlModel

noncomputable section
open scoped BigOperators
namespace RetainedLC
variable {A : Type*}
/-- The finite physical state type is not merely a formal hypothesis: the quadratic
    form of a rank-one density matrix factorizes for every complex wave packet. -/
theorem pure_quadratic (s : Finset (Basis A)) (ψ f : Basis A → ℂ) :
    (∑ x ∈ s, ∑ y ∈ s, star (f x) * (ψ x * star (ψ y)) * f y) =
    (∑ x ∈ s, star (f x) * ψ x) * star (∑ x ∈ s, star (f x) * ψ x) := by
  simp only [star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x hx
  apply Finset.sum_congr rfl; intro y hy
  ring

def pureState (s : Finset (Basis A)) (ψ : Basis A → ℂ)
    (hnorm : (∑ x ∈ s, ψ x * star (ψ x)) = 1) : State s where
  entry x y := ψ x * star (ψ y)
  herm := by intros; simp [mul_comm]
  trace_one := hnorm
  positive f := by
    rw [pure_quadratic s ψ f]
    let z := ∑ x ∈ s, star (f x) * ψ x
    change 0 ≤ (z * star z).re
    have e : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_pow,Complex.star_def] using Complex.mul_conj' z
    rw [e, Complex.ofReal_re]; positivity

theorem pureState_entry (s : Finset (Basis A)) (ψ : Basis A → ℂ)
    (hnorm : (∑ x ∈ s, ψ x * star (ψ x)) = 1) (x y : Basis A) :
    (pureState s ψ hnorm).entry x y = ψ x * star (ψ y) := rfl

end RetainedLC
