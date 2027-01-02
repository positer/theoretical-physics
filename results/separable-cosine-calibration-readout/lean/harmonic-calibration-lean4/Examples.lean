import Cross
import Mathlib.Data.Fintype.Sum
namespace BandCal
noncomputable section

def crossEquiv {I : Type*} [DecidableEq I] (a : I) : crossDomain a ≃ I ⊕ {j : I // j ≠ a} where
  toFun := fun s => if h : s.val.1=a then .inl s.val.2 else .inr ⟨s.val.1,h⟩
  invFun := fun z => match z with
    | .inl j => ⟨(a,j),Or.inl rfl⟩
    | .inr i => ⟨(i.val,a),Or.inr rfl⟩
  left_inv := by
    rintro ⟨⟨i,j⟩,hi|hj⟩ <;> dsimp at *
    · change i = a at hi; subst i; simp; rfl
    · change j = a at hj; subst j; by_cases h : i=a <;> simp [h] <;> rfl
  right_inv := by
    rintro (y|⟨y,hy⟩)
    · simp
    · simp [hy]

/-- Counting the identified anchor only once. -/
theorem cross_count {N : ℕ} (a : Fin N) : Nat.card (crossDomain a) = 2*N-1 := by
  rw [Nat.card_congr (crossEquiv a),Nat.card_eq_fintype_card,Fintype.card_sum,
    Fintype.card_subtype_compl (·=a),Fintype.card_subtype_eq, Fintype.card_fin]
  have := a.isLt; omega

theorem example_grid (η : ℝ) (hη : 0 ≤ η) :
    gridAmb (gridPoint 3) (3/4) (2/3) η ↔ 3/68 ≤ η := by
  rw [regular_threshold (by decide : 2≤3) (by norm_num) (by norm_num) (by norm_num) hη]
  norm_num [gamma,step,thres,Real.cos_pi_div_three]

theorem example_cross (a : Fin 3) (η : ℝ) (hη : 0 ≤ η) :
    crossAmb (gridPoint 3) a (3/4) (2/3) η ↔ 1/32 ≤ η := by
  rw [cross_threshold a (regular_width (by decide : 2≤3)) (by norm_num) (by norm_num) (by norm_num) hη]
  norm_num [gamma,step,Real.cos_pi_div_three]

theorem axis_reflect (x φ : ℝ) : Real.cos (-x-φ) = Real.cos (x-(-φ)) := by
  rw [show -x-φ=-(x-(-φ)) by ring,Real.cos_neg]

theorem gamma_two : gamma 2 = 0 := by norm_num [gamma,step,Real.cos_pi_div_two]
end
end BandCal
