import Coverage
namespace UniformTag
open M0031
noncomputable section
def inside (f : W 3 → ℝ) (w : W 3) : ℝ := if hit 3 w then f w else 0
def det (f : W 3 → ℝ) := ∀ w, f w = 0 ∨ f w = 1
theorem det_valid (f : W 3 → ℝ) (h : det f) : valid f := by
  intro w;rcases h w with h|h <;> rw [h] <;> norm_num
theorem count_integer (n : ℕ) (g : W n → ℝ) (h : ∀ v, g v=0 ∨ g v=1) :
    ∃ k : ℕ, sumW n g = (k:ℝ) := by
  induction n with
  | zero =>
    rcases h () with H|H
    · exact ⟨0,by simpa [sumW,E] using H⟩
    · exact ⟨1,by simpa [sumW,E] using H⟩
  | succ n ih =>
    classical
    have H (x : Obs) := ih (fun v=>g (x,v)) (fun v=>h (x,v))
    choose k hk using H
    refine ⟨∑ x,k x,?_⟩;rw [sum_succ,Nat.cast_sum];exact Finset.sum_congr rfl (fun i _=>hk i)
theorem spec_cfac (l : ℝ) : cfac 3 l = (1:ℝ)/144^3 := by norm_num [cfac]
theorem nom (w : W 3) (hw : hit 3 w) : gap 3 0 w = -13/144^3 := by
  rw [full_atom 3 (by decide) 0 w hw,spec_cfac];norm_num
theorem adverse (w : W 3) (hw : hit 3 w) : gap 3 (1/3) w = 31/144^3 := by
  rw [full_atom 3 (by decide) (1/3) w hw,spec_cfac];norm_num
def present (w : W 3) : ℝ := if hit 3 w then 1 else 0
theorem size3 : sumW 3 present = 12 := by
  unfold present;rw [event_count];norm_num [Nat.choose]
theorem end0 (f : W 3 → ℝ) (hf : valid f) :
    (13/144^3) * sumW 3 (inside f) ≤ regret 3 0 f := by
  rw [regret_eq,←sum_scale];apply sum_mono;intro w
  by_cases hw : hit 3 w
  · rw [inside,if_pos hw,nom w hw,loss];norm_num
  · rw [inside,if_neg hw,mul_zero];exact loss_nonneg (hf w)
theorem end1 (f : W 3 → ℝ) (hf : valid f) :
    (31/144^3) * (12 - sumW 3 (inside f)) ≤ regret 3 (1/3) f := by
  rw [regret_eq,←size3,←sum_sub,←sum_scale];apply sum_mono;intro w
  by_cases hw : hit 3 w
  · rw [inside,present,if_pos hw,if_pos hw,adverse w hw,loss];norm_num;linarith
  · rw [inside,present,if_neg hw,if_neg hw,sub_self,mul_zero];exact loss_nonneg (hf w)
theorem det_lower (f : W 3 → ℝ) (hf : det f) :
    117/144^3 ≤ max (regret 3 0 f) (regret 3 (1/3) f) := by
  have HI (w : W 3) : inside f w = 0 ∨ inside f w = 1 := by
    by_cases h : hit 3 w <;> simp [inside,h,hf w]
  obtain ⟨k,hk⟩:=count_integer 3 _ HI
  by_cases h : k≤8
  · apply le_trans _ (le_max_right ..)
    have H:=end1 f (det_valid f hf);rw [hk] at H
    have k8 : (k:ℝ)≤8 := by exact_mod_cast h
    linarith
  · apply le_trans _ (le_max_left ..)
    have H:=end0 f (det_valid f hf);rw [hk] at H
    have k9 : (9:ℝ)≤k := by exact_mod_cast (show 9≤k by omega)
    linarith
def nine : Finset (List Cell) := ((patterns.erase [z,x,x]).erase [z,x,y]).erase [z,y,x]
theorem nine_count : nine.card=9 := by decide
theorem nine_sub : nine ⊆ patterns := by decide
def take9 (w : W 3) : ℝ := if marks 3 w ∈ nine then 1 else 0
theorem accept_size : sumW 3 take9=9 := by
  have h (w : W 3) : take9 w = ∑ L ∈ nine, if marks 3 w=L then (1:ℝ) else 0 := by
    by_cases h : marks 3 w∈nine <;> simp [take9,h]
  simp_rw [show take9 = fun w => ∑ L ∈ nine, if marks 3 w=L then (1:ℝ) else 0 by funext w;exact h w]
  rw [sum_interchange]
  calc _ = ∑ _L ∈ nine, (1:ℝ) := by
         apply Finset.sum_congr rfl;intro L hl;rw [←markNumber,num_eq,patterns_length _ (nine_sub hl)];norm_num [Nat.choose]
       _ = _ := by simp [nine_count]
def policy9 (w : W 3) : ℝ := if hit 3 w then take9 w else policy w
theorem deterministic9 : det policy9 := by
  intro w;by_cases h : hit 3 w
  · simp only [policy9,if_pos h,take9];split <;> simp
  · simp only [policy9,if_neg h,policy];split <;> simp
def poly (l : ℝ) := (12*l)^2+7*(12*l)-13
theorem regret9 (l : ℝ) (hl : 0≤l) (hu : l≤1/3) :
    regret 3 l policy9 = 12*max (cfac 3 l * poly l) 0 - 9*(cfac 3 l * poly l) := by
  let d := cfac 3 l * poly l
  have pt (w : W 3) : loss (gap 3 l w) (policy9 w)=max d 0*present w - d*take9 w := by
    by_cases h : hit 3 w
    · rw [policy9,if_pos h,present,if_pos h,mul_one,full_atom 3 (by decide) l w h];rfl
    · have nh : marks 3 w ∉ nine := fun hm=>h (nine_sub hm)
      rw [policy9,if_neg h,off_event l hl hu w h,present,if_neg h,take9,if_neg nh];ring
  rw [regret_eq];simp_rw [pt];rw [sum_sub,sum_scale,sum_scale,size3,accept_size];dsimp [d];ring
theorem det_upper (l : ℝ) (hl : 0≤l) (hu : l≤1/3) : regret 3 l policy9 ≤ 117/144^3 := by
  rw [regret9 l hl hu,spec_cfac,poly]
  have H:=poly_range l hl hu;by_cases h : 0≤(1/144^3:ℝ)*((12*l)^2+7*(12*l)-13)
  · rw [max_eq_left h];nlinarith [H.2]
  · rw [max_eq_right (le_of_not_ge h)];nlinarith [H.1]
theorem det_minimax : (∃ f : W 3 → ℝ, det f ∧
      ∀ l : ℝ, 0≤l → l≤1/3 → regret 3 l f ≤ (39/4)/248832) ∧
    (∀ f : W 3 → ℝ, det f → ∃ l : ℝ, 0≤l ∧ l≤1/3 ∧
      (39/4)/248832 ≤ regret 3 l f) := by
  rw [show (39/4:ℝ)/248832=117/144^3 by norm_num]
  refine ⟨⟨policy9,deterministic9,det_upper⟩,?_⟩
  intro f hf;rcases le_max_iff.mp (det_lower f hf) with h|h
  · exact ⟨0,by norm_num,by norm_num,h⟩
  · exact ⟨1/3,by norm_num,le_rfl,h⟩
theorem det_optimizer_count (f : W 3 → ℝ) (hf : det f)
    (h0 : regret 3 0 f ≤ 117/144^3) (h1 : regret 3 (1/3) f ≤ 117/144^3) :
    sumW 3 (inside f) = 9 := by
  have HI (w : W 3) : inside f w = 0 ∨ inside f w = 1 := by
    by_cases h : hit 3 w <;> simp [inside,h,hf w]
  obtain ⟨k,hk⟩ := count_integer 3 _ HI
  have H0:=end0 f (det_valid f hf);have H1:=end1 f (det_valid f hf)
  rw [hk] at H0 H1 ⊢
  have hx : (k:ℝ)≤9 := by linarith
  have hy : (8:ℝ)<k := by linarith
  have h9 : k≤9 := by exact_mod_cast hx
  have h8 : 8<k := by exact_mod_cast hy
  exact_mod_cast (show k=9 by omega)
end
end UniformTag
