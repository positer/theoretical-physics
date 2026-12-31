import CalRule
namespace CalLaw
open UniformTag
noncomputable section
set_option maxHeartbeats 4000000
theorem bern_3_0 (l : ℝ) (hl : 0≤l) (hu : l≤1/3) : 0≤13*q0 3 + poly l*rate 3 l := by
  have hy : 0≤1-3*l := by linarith
  calc 0 ≤ (90248/6683)*(3*l)^1*(1-3*l)^4+(465346/6683)*(3*l)^2*(1-3*l)^3+(870293/6683)*(3*l)^3*(1-3*l)^2+(702160/6683)*(3*l)^4*(1-3*l)^1+(31)*(3*l)^5*(1-3*l)^0 := by positivity
       _ = _ := by norm_num [rate,q0,u,poly] <;> ring
theorem bern_3_1 (l : ℝ) (hl : 0≤l) (hu : l≤1/3) : 0≤13*q0 3 - poly l*(1-rate 3 l) := by
  have hy : 0≤1-3*l := by linarith
  calc 0 ≤ (13)*(3*l)^0*(1-3*l)^5+(337519/6683)*(3*l)^1*(1-3*l)^4+(478712/6683)*(3*l)^2*(1-3*l)^3+(295555/6683)*(3*l)^3*(1-3*l)^2+(67275/6683)*(3*l)^4*(1-3*l)^1 := by positivity
       _ = _ := by norm_num [rate,q0,u,poly] <;> ring
end
end CalLaw
