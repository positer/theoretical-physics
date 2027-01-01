import CalPhaseBand
noncomputable section
namespace CalShear
open PhaseLC RetainedLC
open scoped BigOperators
theorem root_eq : zeta 5 = cis (2*Real.pi/5) := by
  unfold cis zeta; congr 1; push_cast; ring

theorem root_phase (j k : ℕ) :
    (zeta 5^(-(j:ℤ)))^k = cis (-2*Real.pi*j*k/5) := by
  rw [root_eq,←zpow_natCast,←zpow_mul]
  unfold cis
  rw [←Complex.exp_int_mul]
  congr 1; push_cast; ring

theorem radial_synthesis (f : ℕ→ℂ) (j : ℕ) (hj : j<5) (T : ℝ) (hT : T≠0) :
  (∑ k∈Finset.range 5, coeff f k*cis (-(j*T)*(2*Real.pi*k/(5*T))))=f j := by
  rw [←synth f j hj]
  apply Finset.sum_congr rfl; intro k hk
  rw [root_phase]; congr 2; field_simp
end CalShear
