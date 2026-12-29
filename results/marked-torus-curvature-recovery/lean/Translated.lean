import BoxIndex
open Finset UnitAddTorus
open scoped BigOperators ComplexConjugate
namespace TorusBridge
noncomputable section

theorem monomial_at_sub (k : K) (x y : X) :
    mFourier k (x-y) = mFourier k x * mFourier (-k) y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, Pi.neg_apply, fourier_apply,
    sub_eq_add_neg, smul_add, smul_neg, neg_smul, AddCircle.toCircle_add, Circle.coe_mul,
    Finset.prod_mul_distrib]

theorem monomial_norm (k : K) (y : X) : ‖mFourier k y‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_apply, norm_prod,
    Circle.norm_coe, Finset.prod_const_one]

theorem density_at_sub (s : Finset K) (u : K → ℂ) (x y : X) :
    density s u (x-y) = density s (fun k => u k * mFourier (-k) y) x := by
  unfold density packet
  simp_rw [monomial_at_sub]
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem translated_coeff (s : Finset K) (u : K → ℂ) (m : K) (y : X) :
    mFourierCoeff (fun x : X => density s u (x-y)) m =
      mFourier (-m) y * mFourierCoeff (density s u) m := by
  simp_rw [density_at_sub]
  rw [density_coeff, density_coeff]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : m = k-j
  · subst m
    simp only [ite_true, map_mul, sub_eq_add_neg, mFourier_add, mFourier_neg,
      starRingEnd_self_apply]
    ring
  · simp [h]

theorem translated_modulus (s : Finset K) (u : K → ℂ) (m : K) (y : X) :
    ‖mFourierCoeff (fun x : X => density s u (x-y)) m‖ = ‖mFourierCoeff (density s u) m‖ := by
  rw [translated_coeff, norm_mul, monomial_norm, one_mul]

theorem physical_translated_curvature (N : ℕ) (a b c : ℝ) (m : K) (y : X)
    (h : m ∈ box N) :
    deriv (deriv (fun t => ‖mFourierCoeff
      (fun x : X => density (box N) (amp (wt N) (en a b c) t) (x-y)) m‖)) 0 =
      ∑ k ∈ overlap N m, -((wt N)^2 * (en a b c k - en a b c (k-m))^2) := by
  simp_rw [translated_modulus]
  exact curvature_overlap N a b c m (mode_in_overlap N m h)

end
#print axioms monomial_at_sub
#print axioms monomial_norm
#print axioms density_at_sub
#print axioms translated_coeff
#print axioms translated_modulus
#print axioms physical_translated_curvature
end TorusBridge
