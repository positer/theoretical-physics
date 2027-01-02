import NTag.NAngleAcute
namespace NTag.Qutrit.Res.Coh
noncomputable section
theorem two_reaches_full (R:ℝ):
 value (theta R)∈TrueScores 2 1 R ↔ 0≤Real.cos (theta R) ∨ Real.cos (theta R)= -1:=by
 by_cases h:0≤Real.cos (theta R)
 · exact ⟨fun _=>Or.inl h, fun _=>(true_two_acute R h).1⟩
 · have n:=lt_of_not_ge h
   rw [(value_one_iff _).2 n.le,two_perfect_iff n,or_iff_right h]
theorem acute_all (R:ℝ) (h:0≤Real.cos (theta R)):
 let b:=2*Real.sqrt (4-3*(Real.cos (theta R))^2)/3
 IsGreatest (TrueScores 1 1 R) (max (2/3) (1/6+b/2)) ∧
 IsGreatest (TrueScores 2 1 R) (1/3+b/2) ∧
 IsGreatest (TrueScores 3 1 R) (1/3+b/2):=by
 dsimp only
 rw [←Bv_formula]
 have e:value (theta R)=1/3+Bv (theta R)/2 := by
   rw [value,max_eq_left h,Bv_formula];ring
 exact ⟨true_one_acute R h,e ▸ true_two_acute R h,e ▸ true_full R⟩
theorem coherent_classification (R:ℝ):
 IsGreatest (TrueScores 3 1 R) (value (theta R)) ∧
 (value (theta R)∈TrueScores 2 1 R ↔ 0≤Real.cos (theta R) ∨ Real.cos (theta R)= -1) ∧
 (IsGreatest (TrueScores 1 1 R) (2/3) ↔ Real.sqrt (7/12)≤Real.cos (theta R)) ∧
 (∀ v∈TrueScores 1 1 R, v ≤ 5/6) ∧
 ((5/6:ℝ)∈TrueScores 1 1 R ↔ Real.cos (theta R)=0 ∨ Real.cos (theta R)= -1) :=
 ⟨true_full R,two_reaches_full R,true_one_blind R,one_cap R,cap_iff R⟩
end
end NTag.Qutrit.Res.Coh
