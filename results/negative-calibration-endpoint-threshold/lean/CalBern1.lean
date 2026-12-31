import CalRule
namespace CalLaw
open UniformTag
noncomputable section
set_option maxHeartbeats 4000000
theorem bern_1_0 (l : ℝ) (hl : 0≤l) (hu : l≤1/3) : 0≤13*q0 1 + poly l*rate 1 l := by
  have hy : 0≤1-3*l := by linarith
  calc 0 ≤ (4171/233)*(3*l)^1*(1-3*l)^2+(11186/233)*(3*l)^2*(1-3*l)^1+(31)*(3*l)^3*(1-3*l)^0 := by positivity
       _ = _ := by norm_num [rate,q0,u,poly] <;> ring
theorem bern_1_1 (l : ℝ) (hl : 0≤l) (hu : l≤1/3) : 0≤13*q0 1 - poly l*(1-rate 1 l) := by
  have hy : 0≤1-3*l := by linarith
  calc 0 ≤ (13)*(3*l)^0*(1-3*l)^3+(6734/233)*(3*l)^1*(1-3*l)^2+(3497/233)*(3*l)^2*(1-3*l)^1 := by positivity
       _ = _ := by norm_num [rate,q0,u,poly] <;> ring
end
end CalLaw
