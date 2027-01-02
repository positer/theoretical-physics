import NTag.NResAlg
namespace NTag.Qutrit.Res
noncomputable section
def tA:ℝ:=(2*Real.sqrt 6-3)/9
def tB:ℝ:=(2*Real.sqrt 3-1)/9
theorem switches {t:ℝ} (ht:0≤t) :
    (c t≤1 ↔ t≤tA) ∧ (c t≤5/9+2*t ↔ tB≤t) := by
  have h:=csq ht; unfold sqc at h
  have h1:=Real.sq_sqrt (by norm_num:(0:ℝ)≤6)
  have h2:=Real.sq_sqrt (by norm_num:(0:ℝ)≤3)
  have hc:0≤c t:=Real.sqrt_nonneg _
  have a0:0≤tA:=by unfold tA; nlinarith [Real.sqrt_nonneg (6:ℝ)]
  have b0:0≤tB:=by unfold tB;nlinarith [Real.sqrt_nonneg (3:ℝ)]
  have ha:3*tA^2+2*tA=5/9:=by unfold tA;nlinarith
  have hb:tB^2+2/9*tB=11/81:=by unfold tB;nlinarith
  constructor
  · constructor
    · intro hh;by_contra! k
      nlinarith [mul_pos (sub_pos.mpr k) (show 0<t+tA+2/3 by linarith),mul_nonneg (sub_nonneg.mpr hh) (show 0≤1+c t by linarith)]
    · intro hh;by_contra! k
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0≤t+tA+2/3 by linarith),mul_pos (sub_pos.mpr k) (show 0<1+c t by linarith)]
  · constructor
    · intro hh;by_contra! k
      nlinarith [mul_pos (sub_pos.mpr k) (show 0<t+tB+2/9 by linarith),mul_nonneg (sub_nonneg.mpr hh) (show 0≤5/9+2*t+c t by linarith)]
    · intro hh;by_contra! k
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0≤t+tB+2/9 by linarith),mul_pos (sub_pos.mpr k) (show 0<5/9+2*t+c t by linarith)]
end
end NTag.Qutrit.Res
