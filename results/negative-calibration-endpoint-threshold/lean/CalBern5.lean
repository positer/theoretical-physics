import CalRule
namespace CalLaw
open UniformTag
noncomputable section
set_option maxHeartbeats 4000000
theorem bern_5_0 (l : ℝ) (hl : 0≤l) (hu : l≤1/3) : 0≤13*q0 5 + poly l*rate 5 l := by
  have hy : 0≤1-3*l := by linarith
  calc 0 ≤ (1617380/197963)*(3*l)^1*(1-3*l)^6+(13978040/197963)*(3*l)^2*(1-3*l)^5+(46130260/197963)*(3*l)^3*(1-3*l)^4+(76775070/197963)*(3*l)^4*(1-3*l)^3+(69127141/197963)*(3*l)^5*(1-3*l)^2+(32258316/197963)*(3*l)^6*(1-3*l)^1+(31)*(3*l)^7*(1-3*l)^0 := by positivity
       _ = _ := by norm_num [rate,q0,u,poly] <;> ring
theorem bern_5_1 (l : ℝ) (hl : 0≤l) (hu : l≤1/3) : 0≤13*q0 5 - poly l*(1-rate 5 l) := by
  have hy : 0≤1-3*l := by linarith
  calc 0 ≤ (13)*(3*l)^0*(1-3*l)^7+(14089049/197963)*(3*l)^1*(1-3*l)^6+(31596747/197963)*(3*l)^2*(1-3*l)^5+(37221925/197963)*(3*l)^3*(1-3*l)^4+(24314875/197963)*(3*l)^4*(1-3*l)^3+(8352500/197963)*(3*l)^5*(1-3*l)^2+(1178125/197963)*(3*l)^6*(1-3*l)^1 := by positivity
       _ = _ := by norm_num [rate,q0,u,poly] <;> ring
end
end CalLaw
