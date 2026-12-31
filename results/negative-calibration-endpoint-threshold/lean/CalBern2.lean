import CalRule
namespace CalLaw
open UniformTag
noncomputable section
set_option maxHeartbeats 4000000
theorem bern_2_0 (l : ℝ) (hl : 0≤l) (hu : l≤1/3) : 0≤13*q0 2 + poly l*rate 2 l := by
  have hy : 0≤1-3*l := by linarith
  calc 0 ≤ (19672/1243)*(3*l)^1*(1-3*l)^3+(75953/1243)*(3*l)^2*(1-3*l)^2+(95022/1243)*(3*l)^3*(1-3*l)^1+(31)*(3*l)^4*(1-3*l)^0 := by positivity
       _ = _ := by norm_num [rate,q0,u,poly] <;> ring
theorem bern_2_1 (l : ℝ) (hl : 0≤l) (hu : l≤1/3) : 0≤13*q0 2 - poly l*(1-rate 2 l) := by
  have hy : 0≤1-3*l := by linarith
  calc 0 ≤ (13)*(3*l)^0*(1-3*l)^4+(49504/1243)*(3*l)^1*(1-3*l)^3+(48607/1243)*(3*l)^2*(1-3*l)^2+(15470/1243)*(3*l)^3*(1-3*l)^1 := by positivity
       _ = _ := by norm_num [rate,q0,u,poly] <;> ring
end
end CalLaw
