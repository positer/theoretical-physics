import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
set_option autoImplicit false
noncomputable section
open Complex
namespace FW
def ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * I / 15)
def z : ℂ := ζ ^ 6
def eig (w : ℕ) (i : Fin 5) := ζ ^ ((if i.val < 3 then 2 else 12) * w)
def U (w : ℕ) : Matrix (Fin 5) (Fin 5) ℂ := Matrix.diagonal (eig w)
def W (w k : ℕ) (i : Fin 5) := (eig w i)^k
theorem root_unit : ‖ζ‖ = 1 := by
  rw [ζ, norm_exp]; simp
theorem root_period : ζ ^ 15 = 1 := by
  change (Complex.exp _) ^ 15 = 1
  rw [← Complex.exp_nat_mul, show (15:ℕ) * (2 * (Real.pi:ℂ) * I / 15) = 2 * (Real.pi:ℂ) * I by push_cast; ring]
  exact Complex.exp_two_pi_mul_I
theorem root_reduce (k : ℕ) : ζ ^ k = ζ ^ (k % 15) := by
  conv_lhs => rw [← Nat.mod_add_div k 15, pow_add, pow_mul, root_period, one_pow, mul_one]
theorem z_unit : ‖z‖ = 1 := by simp [z, norm_pow, root_unit]
theorem eigen_unit (w : ℕ) (i : Fin 5) : ‖eig w i‖ = 1 := by unfold eig; split <;> simp [norm_pow,root_unit]
theorem W_unit (w k : ℕ) (i : Fin 5) : ‖W w k i‖ = 1 := by simp [W, norm_pow,eigen_unit]
theorem central_lift (i : Fin 5) : eig 8 i = z * eig 5 i := by
  simp only [eig,z]
  split
  · rw [←pow_add]
  · rw [←pow_add]
    exact (root_reduce 96).trans (root_reduce 66).symm
theorem central_winding (k : ℕ) (i : Fin 5) : W 8 k i = z^k * W 5 k i := by
  simp [W,central_lift,mul_pow]
theorem winding_matrix (w k : ℕ) : U w ^ k = Matrix.diagonal (W w k) := by
  rw [U, Matrix.diagonal_pow]; rfl
theorem z_chord (k : ℕ) : ‖1 - z ^ k‖ / 2 = |Real.sin (2 * Real.pi * k / 5)| := by
  rw [norm_sub_rev,z, ← pow_mul]
  change ‖(Complex.exp _) ^ (6*k) - 1‖ / 2 = _
  rw [← Complex.exp_nat_mul]
  have h : ((6*k:ℕ):ℂ) * (2 * (Real.pi:ℂ) * I / 15) = I * ((4*Real.pi*(k:ℝ)/5:ℝ):ℂ) := by push_cast; ring
  rw [h,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [show 4*Real.pi*(k:ℝ)/5/2=2*Real.pi*k/5 by ring]; ring
def admissible (w : Fin 15) : Prop := (5*w.val)%15 ≠ 0
instance (w : Fin 15) : Decidable (admissible w) := inferInstanceAs (Decidable (_ ≠ _))
theorem admissible_count : (Finset.univ.filter admissible).card = 10 := by decide
def L (w : Fin 15) : ℝ := 4 * 15 * Real.sin (5 * Real.pi * w.val / 15)^2
theorem threshold (w : Fin 15) (h : admissible w) : L w = 45 := by
  have hc : w.val % 3 = 1 ∨ w.val % 3 = 2 := by unfold admissible at h; omega
  have hd := Nat.mod_add_div w.val 3
  unfold L
  rw [show 5 * Real.pi * ↑w.val / 15 = Real.pi * (w.val % 3:ℕ) / 3 + (w.val / 3 : ℕ) * Real.pi by
        have hd' := congrArg (fun n:ℕ => (n:ℝ)) hd
        push_cast at hd'; nlinarith [congrArg (fun a:ℝ=> a*Real.pi) hd']]
  rw [Real.sin_add_nat_mul_pi, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num
  rcases hc with h | h <;> rw [h] <;> norm_num
  · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  · rw [show Real.pi * 2 / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
end FW
