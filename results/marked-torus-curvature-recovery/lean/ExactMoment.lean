import Measured
import Packet

open Finset UnitAddTorus
open scoped BigOperators
namespace TorusExact
noncomputable section
open TorusBridge MarkedPacket

theorem real_card (n : ℕ) : (MarkedPacket.card n : ℝ) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [MarkedPacket.card, ih, Nat.cast_succ]

theorem row_sum (n : ℕ) (p x : ℝ) :
    MarkedPacket.row p n x = ∑ i ∈ range n, (x+2*(i:ℝ)*p)^2 := by
  induction n generalizing x with
  | zero => simp [MarkedPacket.row]
  | succ n ih =>
    rw [MarkedPacket.row, ih, Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem grid_sum (n m : ℕ) (p q x : ℝ) :
    MarkedPacket.grid m p q n x =
      ∑ i ∈ range n, ∑ j ∈ range m, (x+2*(i:ℝ)*p+2*(j:ℝ)*q)^2 := by
  induction n generalizing x with
  | zero => simp [MarkedPacket.grid]
  | succ n ih =>
    rw [MarkedPacket.grid, ih, row_sum, Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem centered_finset (n m : ℕ) (p q : ℝ) :
    (∑ i ∈ range n, ∑ j ∈ range m,
        ((2*(i:ℝ)-((n:ℝ)-1))*p+(2*(j:ℝ)-((m:ℝ)-1))*q)^2) =
    MarkedPacket.centered n m p q := by
  rw [MarkedPacket.centered, grid_sum, real_card, real_card]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The observed number is the second derivative of a true density coefficient modulus. -/
def obs (N : ℕ) (a b c : ℝ) (m : K) (y : X) : ℝ :=
  deriv (deriv (fun t => ‖mFourierCoeff
    (fun x : X => density (box N) (amp (wt N) (en a b c) t) (x-y)) m‖)) 0

theorem obs_eq_centered (N : ℕ) (a b c : ℝ) (m : K) (y : X) (h : m ∈ box N) :
    obs N a b c m y = -(wt N)^2 * MarkedPacket.centered
      (width N (m 0)) (width N (m 1))
      (a*(m 0:ℝ)+b*(m 1:ℝ)) (b*(m 0:ℝ)+c*(m 1:ℝ)) := by
  rw [obs, measured_centered_rect N a b c m y h, ← centered_finset]
  simp only [Finset.mul_sum, neg_mul]

theorem obs_moment (N : ℕ) (a b c : ℝ) (m : K) (y : X) (h : m ∈ box N) :
    3 * obs N a b c m y =
    -(wt N)^2 * ((width N (m 0):ℕ):ℝ) * (width N (m 1):ℕ) *
    (((((width N (m 0):ℕ):ℝ)^2-1))*(a*(m 0:ℝ)+b*(m 1:ℝ))^2 +
     ((((width N (m 1):ℕ):ℝ)^2-1))*(b*(m 0:ℝ)+c*(m 1:ℝ))^2) := by
  rw [obs_eq_centered _ _ _ _ _ _ h]
  have H := MarkedPacket.centered_packet_second (width N (m 0)) (width N (m 1))
    (a*(m 0:ℝ)+b*(m 1:ℝ)) (b*(m 0:ℝ)+c*(m 1:ℝ))
  simp only [real_card] at H
  linear_combination -(wt N)^2 * H

end
#print axioms real_card
#print axioms row_sum
#print axioms grid_sum
#print axioms centered_finset
#print axioms obs_eq_centered
#print axioms obs_moment
end TorusExact
