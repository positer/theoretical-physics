import Translated
import Rectangle
open Finset UnitAddTorus
open scoped BigOperators
namespace TorusBridge
noncomputable section

theorem centered_real (N : ℕ) (h : ℤ) (i : ℕ) (hh : -(N:ℤ) ≤ h ∧ h ≤ (N:ℤ)) :
    2*((lower N h:ℝ) + i)-(h:ℝ) = 2*(i:ℝ)-((width N h:ℝ)-1) := by
  exact_mod_cast centered_offset N h i hh

/-- The actual continuous, Haar measured, translated torus packet produces a real
rectangle sum of centered linear energy increments. There are no assumed derivatives. -/
theorem measured_centered_rect (N : ℕ) (a b c : ℝ) (m : K) (y : X)
    (h : m ∈ box N) :
  deriv (deriv (fun t => ‖mFourierCoeff
    (fun x : X => density (box N) (amp (wt N) (en a b c) t) (x-y)) m‖)) 0 =
  ∑ i ∈ range (width N (m 0)), ∑ j ∈ range (width N (m 1)),
    -((wt N)^2 * ((2*(i:ℝ)-((width N (m 0):ℝ)-1)) * (a*(m 0:ℝ)+b*(m 1:ℝ))
                 +(2*(j:ℝ)-((width N (m 1):ℝ)-1)) * (b*(m 0:ℝ)+c*(m 1:ℝ)))^2) := by
  rw [physical_translated_curvature N a b c m y h, sum_overlap_rect]
  have hx : ∀ e : Fin 2, -(N:ℤ) ≤ m e ∧ m e ≤ (N:ℤ) := by
    obtain ⟨l,r⟩ := Finset.mem_Icc.mp h
    exact fun e => ⟨l e,r e⟩
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [energy_gap_linear]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_add, Int.cast_natCast]
  rw [centered_real N (m 0) i (hx 0), centered_real N (m 1) j (hx 1)]

end
#print axioms centered_real
#print axioms measured_centered_rect
end TorusBridge
