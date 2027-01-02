import NTag.NResEnd
namespace NTag.Qutrit.Res
noncomputable section
theorem switch_separation : 0<tA ∧ tA<2/9 ∧ 2/9<tB ∧ tB<1/3 := by
  unfold tA tB
  have h:=Real.sq_sqrt (by norm_num : (0:ℝ)≤6)
  have k:=Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have h6:=Real.sqrt_nonneg (6:ℝ); have h3:=Real.sqrt_nonneg (3:ℝ)
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith
theorem matching_at_switches : c tA=1 ∧ c tB=5/9+2*tB := by
  obtain ⟨ha,_,hb,_⟩:=switch_separation
  have hb0:0≤tB:=by linarith
  have A:=csq ha.le; have B:=csq hb0
  have a0:0≤c tA:=Real.sqrt_nonneg _
  have b0:0≤c tB:=Real.sqrt_nonneg _
  have ea:3*tA^2+2*tA=5/9:=by unfold tA;nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ)≤6)]
  have eb:tB^2+2/9*tB=11/81:=by unfold tB;nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ)≤3)]
  unfold sqc at A B
  constructor
  · nlinarith only [A,ea,a0,sq_nonneg (c tA-1)]
  · have eq:(c tB)^2=(5/9+2*tB)^2:=by nlinarith
    calc c tB=Real.sqrt (c tB^2):=(Real.sqrt_sq b0).symm
         _=5/9+2*tB:=by rw [eq,Real.sqrt_sq (by linarith)]
theorem regimes {t:ℝ} (ht:0≤t) :
 (t≤tA → val1 t=2/3 ∧ val2 t=1/3+c t/2) ∧
 (tA≤t → t≤tB → val1 t=1/6+c t/2 ∧ val2 t=1/3+c t/2) ∧
 (tB≤t → val1 t=4/9+t ∧ val2 t=11/18+t) :=by
  obtain ⟨sA,sB⟩:=switches ht
  obtain ⟨a0,a1,b1,b0⟩:=switch_separation
  obtain ⟨ea,eb⟩:=matching_at_switches
  have A (h:tA≤t):1≤c t:=by
    rcases h.eq_or_lt with he|he
    · rw [←he,ea]
    · exact le_of_lt (lt_of_not_ge (fun k=>he.not_ge (sA.mp k)))
  have B (h:t≤tB):5/9+2*t≤c t:=by
    rcases h.eq_or_lt with he|he
    · rw [he,eb]
    · exact le_of_lt (lt_of_not_ge (fun k=>he.not_ge (sB.mp k)))
  rw [(displays t).1];unfold val2
  constructor
  · intro k
    have h1:=sA.mpr k;have h2:=B (by linarith)
    rw [max_eq_left (show 4/9+t≤1/6+c t/2 by linarith),max_eq_left (show 1/6+c t/2≤2/3 by linarith),
      max_eq_left (show 11/18+t≤1/3+c t/2 by linarith)];exact ⟨rfl,rfl⟩
  constructor
  · intro k l
    have h1:=A k; have h2:=B l
    rw [max_eq_left (show 4/9+t≤1/6+c t/2 by linarith),max_eq_right (show 2/3≤1/6+c t/2 by linarith),
      max_eq_left (show 11/18+t≤1/3+c t/2 by linarith)];exact ⟨rfl,rfl⟩
  · intro l
    have h2:=sB.mpr l
    rw [max_eq_right (show 1/6+c t/2≤4/9+t by linarith),max_eq_right (show 2/3≤4/9+t by linarith),
      max_eq_right (show 1/3+c t/2≤11/18+t by linarith)];exact ⟨rfl,rfl⟩
end
end NTag.Qutrit.Res
