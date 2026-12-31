import CalLaw
namespace CalLaw
open M0031 UniformTag
noncomputable section
def onE (s : ℝ) (w : W 3) : ℝ := if hit 3 w then s else policy w
def zeroBit : (m : ℕ) → C m → Bool
| 0, _ => true
| m+1,(false,c) => zeroBit m c
| _+1,(true,_) => false
def rule (m : ℕ) (s : ℝ) : F m :=
fun c=>onE (if zeroBit m c then s else 1)
theorem onE_valid (s : ℝ) (hs : 0≤s ∧ s≤1) : valid (onE s) := by
  intro w; by_cases h : hit 3 w <;> simp [onE,h,hs,policy_valid w]
theorem rule_valid (m : ℕ) (s : ℝ) (hs : 0≤s ∧ s≤1) : admissible (rule m s) := by
  intro c;apply onE_valid;split <;> simp [hs]
theorem const_reg (m : ℕ) (l : ℝ) (h : W 3 → ℝ) :
    jreg m l (fun _=>h)=regret 3 l h := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [factor];change (1-l/2)*jreg m l (fun _=>h)+l/2*jreg m l (fun _=>h)=_
    rw [ih];ring
theorem mixture (m : ℕ) (l s : ℝ) :
    jreg m l (rule m s) =
    (1-l/2)^m*regret 3 l (onE s)+(1-(1-l/2)^m)*regret 3 l (onE 1) := by
  induction m with
  | zero => simp [base,rule,zeroBit]
  | succ m ih =>
    have hf : (fun c=>rule (m+1) s (false,c))=rule m s := by
      funext c;rfl
    have ht : (fun c=>rule (m+1) s (true,c))=fun _ : C m=>onE 1 := by
      funext c;simp [rule,zeroBit]
    rw [factor,hf,ht,ih,const_reg,pow_succ]; ring
theorem gap_c (l : ℝ) (w : W 3) (h : hit 3 w) : gap 3 l w=poly l/144^3 := by
  rw [full_atom 3 (by decide) l w h,spec_cfac,poly];ring
theorem conditional_reg (l s : ℝ) (hl : 0≤l) (hu : l≤1/3) :
    regret 3 l (onE s) = (max (poly l) 0 - poly l*s)/248832 := by
  let v := (max (poly l) 0 - poly l*s)/144^3
  have eq (w : W 3) : loss (gap 3 l w) (onE s w)=v*present w := by
    by_cases h : hit 3 w
    · rw [gap_c l w h,onE,if_pos h,present,if_pos h,mul_one,loss]
      by_cases t : 0≤poly l
      · rw [max_eq_left (by positivity : 0≤poly l/144^3)];dsimp [v];rw [max_eq_left t];ring
      · rw [max_eq_right (by exact div_nonpos_of_nonpos_of_nonneg (le_of_not_ge t) (by norm_num))]
        dsimp [v];rw [max_eq_right (le_of_not_ge t)];ring
    · rw [onE,if_neg h,present,if_neg h,mul_zero,off_event l hl hu w h]
  rw [regret_eq];simp_rw [eq];rw [sum_scale,size3];dsimp [v];ring
def rate (m : ℕ) (l : ℝ) := 1-(1-q0 m)*(1-l/2)^m
theorem actual_reg (m : ℕ) (l : ℝ) (hl : 0≤l) (hu : l≤1/3) :
    jreg m l (rule m (q0 m))=(max (poly l) 0 - poly l*rate m l)/248832 := by
  rw [mixture,conditional_reg _ _ hl hu,conditional_reg _ _ hl hu,rate];ring
end
end CalLaw
