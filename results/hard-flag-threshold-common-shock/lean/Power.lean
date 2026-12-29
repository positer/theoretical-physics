import CapUpper
open Set Finset MeasureTheory ProbabilityTheory
namespace ARM05.Cap
noncomputable section
open ARM05.Rect
def powerH (γ x : ℝ) := -Real.log (1-(2*x)^γ)

/-- The stipulated physical power-tail calibration fits the general theorem;
the exponent γ need not be integral, nor known just approximately. -/
theorem calibrated_power (ν : Measure ARM05.MarginInterval) {γ : ℝ} (hγ : 0<γ)
    (law : ∀ x∈Ioo (0:ℝ) (1/2), ν.real {z:ARM05.MarginInterval | x<(z:ℝ)}=1-(2*x)^γ) :
    Calibration ν (powerH γ) := by
  have ran (x:ℝ) (hx:x∈Ioo (0:ℝ) (1/2)) : 0 < (2*x)^γ ∧ (2*x)^γ < 1 :=
    ⟨Real.rpow_pos_of_pos (by linarith [hx.1]) _,
      Real.rpow_lt_one (by linarith [hx.1]) (by linarith [hx.2]) hγ⟩
  constructor
  · intro x hx
    exact neg_pos.mpr (Real.log_neg (by linarith [(ran x hx).2]) (by linarith [(ran x hx).1]))
  · intro x hx y hy hxy
    apply neg_le_neg; apply Real.log_le_log (by linarith [(ran y hy).2])
    have hh := Real.rpow_le_rpow (by linarith [hx.1] : 0≤2*x) (by linarith : 2*x≤2*y) hγ.le
    linarith
  · intro x hx; rw [law x hx]; unfold powerH
    rw [neg_neg,Real.exp_log (by linarith [(ran x hx).2])]

#print axioms calibrated_power
end
end ARM05.Cap
