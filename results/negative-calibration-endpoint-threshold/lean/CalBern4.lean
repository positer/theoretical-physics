import CalRule
namespace CalLaw
open UniformTag
noncomputable section
set_option maxHeartbeats 4000000
theorem bern_4_0 (l : ℝ) (hl : 0≤l) (hu : l≤1/3) : 0≤13*q0 4 + poly l*rate 4 l := by
  have hy : 0≤1-3*l := by linarith
  calc 0 ≤ (36044/3293)*(3*l)^1*(1-3*l)^5+(2643420/36223)*(3*l)^2*(1-3*l)^4+(6705872/36223)*(3*l)^3*(1-3*l)^3+(8185913/36223)*(3*l)^4*(1-3*l)^2+(440918/3293)*(3*l)^5*(1-3*l)^1+(31)*(3*l)^6*(1-3*l)^0 := by positivity
       _ = _ := by norm_num [rate,q0,u,poly] <;> ring
theorem bern_4_1 (l : ℝ) (hl : 0≤l) (hu : l≤1/3) : 0≤13*q0 4 - poly l*(1-rate 4 l) := by
  have hy : 0≤1-3*l := by linarith
  calc 0 ≤ (13)*(3*l)^0*(1-3*l)^6+(200694/3293)*(3*l)^1*(1-3*l)^5+(4056117/36223)*(3*l)^2*(1-3*l)^4+(3663140/36223)*(3*l)^3*(1-3*l)^3+(1629550/36223)*(3*l)^4*(1-3*l)^2+(26000/3293)*(3*l)^5*(1-3*l)^1 := by positivity
       _ = _ := by norm_num [rate,q0,u,poly] <;> ring
end
end CalLaw
