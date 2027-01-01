import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace NTag.Qutrit
noncomputable section
def root21 : ℂ := Complex.exp (2*(Real.pi:ℂ)*Complex.I/21)
theorem root21_test (k:ℕ) : root21^k=1 ↔ 21∣k := by
  rw [root21,←Complex.exp_nat_mul]
  convert (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k:=k) (N:=21) (by decide)) using 2
  push_cast; ring
theorem root21_pow : root21^21=1 := (root21_test _).mpr dvd_rfl
theorem root21_no (k:Fin 21) (hk:k.val≠0) : root21^k.val≠1 :=
  fun h=> (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hk) k.isLt) ((root21_test _).mp h)
theorem root21_star : star root21=root21^20 := by
  have hu : root21≠0 := Complex.exp_ne_zero _
  apply mul_left_cancel₀ hu
  have h1 : root21*star root21=1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    norm_num [root21,Complex.norm_exp,Complex.div_ofNat_re,Complex.mul_re]
  rw [h1,←pow_succ',root21_pow]
end
end NTag.Qutrit
