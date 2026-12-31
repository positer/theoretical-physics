import Small
namespace UniformTag
open M0031
noncomputable section
def policy (w : W 3) : ℝ := if hit 3 w then 31/44 else
    if rawGap 0 (marks 3 w) ≥ 0 then 1 else 0
theorem policy_valid : valid policy := by
  intro w; unfold policy;split <;> try norm_num
  split <;> norm_num
theorem off_event (l : ℝ) (hl : 0≤l) (hu : l≤1/3) (w : W 3) (hw : ¬hit 3 w) :
    loss (gap 3 l w) (policy w)=0 := by
  rw [policy,if_neg hw,gap_factors 3 (by decide)]
  have h₀ : 0≤12*l := by linarith
  have h₁ : 12*l≤4 := by linarith
  rcases sign_small _ (marks_le 3 w) hw _ h₀ h₁ with h|h
  · rw [if_pos h.1,loss,max_eq_left (mul_nonneg (scale_pos 3 (by decide) hu _).le h.2)];ring
  · rw [if_neg (not_le_of_gt h.1),loss,max_eq_right (mul_nonpos_of_nonneg_of_nonpos
      (scale_pos 3 (by decide) hu _).le h.2)];ring
theorem poly_range (l : ℝ) (hl : 0≤l) (hu : l≤1/3) :
    -13 ≤ (12*l)^2+7*(12*l)-13 ∧ (12*l)^2+7*(12*l)-13 ≤ 31 := by
  constructor
  · nlinarith [sq_nonneg l]
  · nlinarith [mul_nonneg hl (sub_nonneg.mpr hu)]
theorem exact_upper (l : ℝ) (hl : 0≤l) (hu : l≤1/3) :
    regret 3 l policy ≤ 403/10948608 := by
  let c : ℝ := (403/44)/144^3
  have pt (w : W 3) : loss (gap 3 l w) (policy w) ≤ c * (if hit 3 w then 1 else 0) := by
    by_cases hw : hit 3 w
    · rw [full_atom 3 (by decide) l w hw,policy,if_pos hw,if_pos hw]
      have hr:=poly_range l hl hu
      unfold loss;rw [sub_le_iff_le_add,max_le_iff];constructor <;> norm_num [cfac,c] <;> nlinarith [hr.1,hr.2]
    · rw [off_event l hl hu w hw,if_neg hw,mul_zero]
  have H:=sum_mono _ _ pt
  rw [←regret_eq,sum_scale,event_count] at H
  convert H using 1 <;> norm_num [c,Nat.choose]
theorem exact_lower (f : W 3 → ℝ) (hf : valid f) :
    (403/10948608 : ℝ) ≤ max (regret 3 0 f) (regret 3 (1/3) f) := by
  convert lower_bound 3 (by decide) f hf using 1 <;> norm_num [B,Nat.descFactorial]
theorem exact_minimax : (∃ f : W 3 → ℝ, valid f ∧
    ∀ l : ℝ, 0≤l → l≤1/3 → regret 3 l f ≤ 403/10948608) ∧
    (∀ f : W 3 → ℝ, valid f → ∃ l : ℝ, 0≤l ∧ l≤1/3 ∧
      403/10948608 ≤ regret 3 l f) := by
  refine ⟨⟨policy,policy_valid,exact_upper⟩,?_⟩
  intro f hf
  rcases le_max_iff.mp (exact_lower f hf) with h|h
  · exact ⟨0,by norm_num,by norm_num,h⟩
  · exact ⟨1/3,by norm_num,le_rfl,h⟩
def risk (n : ℕ) (l : ℝ) (f : W n → ℝ) := (1-contrast n l f)/2
def optimalRisk (n : ℕ) (l : ℝ) := (1-TV n l)/2
theorem risk_regret (n : ℕ) (l : ℝ) (f : W n → ℝ) :
    risk n l f-optimalRisk n l = regret n l f/2 := by unfold risk optimalRisk regret;ring
theorem oracle_attained (n : ℕ) (l : ℝ) : ∃ f : W n → ℝ, valid f ∧ regret n l f=0 := by
  let f (w : W n) : ℝ := if gap n l w ≥ 0 then 1 else 0
  refine ⟨f,?_,?_⟩
  · intro w;unfold f;split <;> simp
  · rw [regret_eq];convert sum_zero n using 2;funext w
    unfold f loss;split
    · next h => rw [max_eq_left h];ring
    · next h => rw [max_eq_right (le_of_not_ge h)];ring
theorem regret_nonneg (n : ℕ) (l : ℝ) (f : W n → ℝ) (hf : valid f) :
    0 ≤ regret n l f := by rw [regret_eq,←sum_zero n];exact sum_mono _ _ (fun v => loss_nonneg (hf v))
theorem full_support_marked {n : ℕ} (hn : 3≤n) {l : ℝ} (hl : 0≤l) (hu : l≤1/3)
    (w : W n) (hw : hit n w) :
    0<weight (law P n l) n w ∧ 0<weight (law Q n l) n w := by
  have H : (3:ℝ)≤n := by exact_mod_cast hn
  have Hn : (0:ℝ)<n := by linarith
  have h : (1+l)/(n:ℝ)<1 := (div_lt_one Hn).2 (by linarith)
  rw [atomP n hn l w hw,atomQ n hn l w hw]
  unfold atom back;constructor <;> positivity [sub_pos.mpr h]
end
end UniformTag
