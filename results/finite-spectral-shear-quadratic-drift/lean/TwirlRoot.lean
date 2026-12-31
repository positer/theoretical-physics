import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Ring

noncomputable section
open scoped BigOperators
namespace RetainedLC
/-- Positive rotation angle 2π/J; taking its inverse permutes the same finite rule. -/
def zeta (J : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (J : ℂ))
theorem zeta_primitive (J : ℕ) (hJ : 0 < J) : IsPrimitiveRoot (zeta J) J :=
  Complex.isPrimitiveRoot_exp J (Nat.ne_of_gt hJ)

theorem zeta_power_character (J : ℕ) (hJ : 0 < J) (d : ℤ) :
    (zeta J ^ d) ^ J = 1 := by
  have hp := (zeta_primitive J hJ).pow_eq_one
  calc
    (zeta J ^ d) ^ J = (zeta J ^ d) ^ (J : ℤ) := by rw [zpow_natCast]
    _ = zeta J ^ (d * (J : ℤ)) := (zpow_mul _ _ _).symm
    _ = (zeta J ^ (J : ℤ)) ^ d := by rw [mul_comm d, zpow_mul]
    _ = 1 := by rw [zpow_natCast, hp, one_zpow]

theorem cyclic_character_sum (J : ℕ) (hJ : 0 < J) (d : ℤ) :
    (∑ j ∈ Finset.range J, (zeta J ^ d)^j) =
      if (J : ℤ) ∣ d then (J : ℂ) else 0 := by
  by_cases h : (J : ℤ) ∣ d
  · have he := ((zeta_primitive J hJ).zpow_eq_one_iff_dvd d).2 h
    simp [h,he]
  · simp only [h, ite_false]
    have hn : zeta J ^ d ≠ 1 := fun e => h (((zeta_primitive J hJ).zpow_eq_one_iff_dvd d).1 e)
    have hh := geom_sum_mul (zeta J ^ d) J
    rw [zeta_power_character J hJ d,sub_self] at hh
    exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hn)

theorem narrow_dvd_iff (J : ℕ) (_hJ : 0 < J) {n n' : ℤ}
    (h : |n-n'| < (J : ℤ)) : (J : ℤ) ∣ n-n' ↔ n=n' := by
  constructor
  · intro hd
    by_contra hn
    have hp : 0 < |n-n'| := abs_pos.mpr (sub_ne_zero.mpr hn)
    have hh : (J : ℤ) ∣ |n-n'| := (dvd_abs _ _).2 hd
    exact (not_le_of_gt h) (Int.le_of_dvd hp hh)
  · intro he; simp [he]

end RetainedLC
