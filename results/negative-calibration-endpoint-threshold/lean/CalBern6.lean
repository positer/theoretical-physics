import CalRule
namespace CalLaw
open UniformTag
noncomputable section
set_option maxHeartbeats 4000000
theorem bern_6_0 (l : ℝ) (hl : 0≤l) (hu : l≤1/3) : 0≤13*q0 6 + poly l*rate 6 l := by
  have hy : 0≤1-3*l := by linarith
  calc 0 ≤ (5677636/1090903)*(3*l)^1*(1-3*l)^7+(67761596/1090903)*(3*l)^2*(1-3*l)^6+(289237428/1090903)*(3*l)^3*(1-3*l)^5+(626100680/1090903)*(3*l)^4*(1-3*l)^4+(769239016/1090903)*(3*l)^5*(1-3*l)^3+(546194617/1090903)*(3*l)^6*(1-3*l)^2+(209721014/1090903)*(3*l)^7*(1-3*l)^1+(31)*(3*l)^8*(1-3*l)^0 := by positivity
       _ = _ := by norm_num [rate,q0,u,poly] <;> ring
theorem bern_6_1 (l : ℝ) (hl : 0≤l) (hu : l≤1/3) : 0≤13*q0 6 - poly l*(1-rate 6 l) := by
  have hy : 0≤1-3*l := by linarith
  calc 0 ≤ (13)*(3*l)^0*(1-3*l)^8+(88586264/1090903)*(3*l)^1*(1-3*l)^7+(233578852/1090903)*(3*l)^2*(1-3*l)^6+(337237160/1090903)*(3*l)^3*(1-3*l)^5+(287920750/1090903)*(3*l)^4*(1-3*l)^4+(145242500/1090903)*(3*l)^5*(1-3*l)^3+(40015625/1090903)*(3*l)^6*(1-3*l)^2+(4631250/1090903)*(3*l)^7*(1-3*l)^1 := by positivity
       _ = _ := by norm_num [rate,q0,u,poly] <;> ring
end
end CalLaw
