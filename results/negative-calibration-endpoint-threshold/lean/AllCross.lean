import AllBridge
namespace AllCal
open M0031 UniformTag CalLaw Set
noncomputable section
abbrev I : Set ℝ := Icc 0 (1/6)
theorem Ine : I.Nonempty := ⟨0,by constructor <;> norm_num⟩
def qfun (m : ℕ) (t : ℝ) (c : B m) := ramp t (cnt m c)
def left (m : ℕ) (t p : ℝ) := L p (qfun m t)
def right (m : ℕ) (t p : ℝ) := R p (qfun m t)
def lm (m : ℕ) (t : ℝ) := sSup (left m t '' I)
def rm (m : ℕ) (t : ℝ) := sSup (right m t '' I)
theorem cont_av {α : Type*} [TopologicalSpace α] (m : ℕ) {p : α→ℝ} (hp : Continuous p)
    {f : B m→α→ℝ} (hf : ∀ c,Continuous (f c)) :
    Continuous (fun z=>av m (p z) (fun c=>f c z)) := by
  induction m with
  | zero => exact hf ()
  | succ m ih =>
    simp only [rec_av]
    exact ((continuous_const.sub hp).mul (ih (fun c=>hf (false,c)))).add
      (hp.mul (ih (fun c=>hf (true,c))))
theorem cont_g : Continuous g := by change Continuous (fun p : ℝ => (12*(2*p))^2 + 7*(12*(2*p))-13);fun_prop
theorem cont_aux (m : ℕ) :
    Continuous (fun z : ℝ×ℝ=>av m z.2 (qfun m z.1)) :=
  cont_av m continuous_snd (f:=fun c z=>ramp z.1 (cnt m c))
    (fun c=>continuous_const.max (continuous_const.min (continuous_fst.sub continuous_const)))
theorem cont_left (m : ℕ) : Continuous (Function.uncurry (left m)) := by
  exact (((cont_g.neg.max continuous_const).comp continuous_snd).mul
    (continuous_const.sub (cont_aux m)))
theorem cont_right (m : ℕ) : Continuous (Function.uncurry (right m)) := by
  exact (((cont_g.max continuous_const).comp continuous_snd).mul (cont_aux m))
theorem cont_lm (m : ℕ) : Continuous (lm m) :=
  isCompact_Icc.continuous_sSup (f:=left m) (cont_left m)
theorem cont_rm (m : ℕ) : Continuous (rm m) :=
  isCompact_Icc.continuous_sSup (f:=right m) (cont_right m)
theorem left_max (m : ℕ) (t : ℝ) :
    ∃ x∈I, lm m t=left m t x ∧ ∀ u∈I, left m t u≤left m t x :=
  isCompact_Icc.exists_sSup_image_eq_and_ge Ine ((cont_left m).comp
    (continuous_const.prodMk continuous_id)).continuousOn
theorem right_max (m : ℕ) (t : ℝ) :
    ∃ x∈I, rm m t=right m t x ∧ ∀ u∈I, right m t u≤right m t x :=
  isCompact_Icc.exists_sSup_image_eq_and_ge Ine ((cont_right m).comp
    (continuous_const.prodMk continuous_id)).continuousOn
theorem zero_av (m : ℕ) (p : ℝ) : av m p (qfun m 0)=0 := by
  convert const_av m p 0 using 2
  funext c
  exact max_eq_left ((min_le_right ..).trans (by simp))
theorem top_av (m : ℕ) (p : ℝ) : av m p (qfun m (m+1))=1 := by
  convert const_av m p 1 using 2
  funext c;have H : (cnt m c : ℝ) ≤ m := by exact_mod_cast cnt_le m c
  simp [qfun,ramp,min_eq_left (by linarith : 1 ≤ (m:ℝ)+1-(cnt m c))]
theorem crossing (m : ℕ) : ∃ t∈Icc (0:ℝ) (m+1), lm m t=rm m t := by
  obtain ⟨u,_,lu,_⟩:=left_max m 0
  obtain ⟨v,_,rv,_⟩:=right_max m 0
  obtain ⟨u',_,lu',_⟩:=left_max m (m+1)
  obtain ⟨v',_,rv',_⟩:=right_max m (m+1)
  have h0 : 0≤lm m 0-rm m 0 := by simp [lu,rv,left,right,L,R,zero_av,a]
  have hT : lm m (m+1)-rm m (m+1)≤0 := by simp [lu',rv',left,right,L,R,top_av,b]
  have iv := intermediate_value_Icc' (show (0:ℝ)≤m+1 by positivity)
    ((cont_lm m).sub (cont_rm m)).continuousOn (show 0∈Icc _ _ from ⟨hT,h0⟩)
  obtain ⟨t,ht,E⟩:=iv
  exact ⟨t,ht,sub_eq_zero.mp E⟩
theorem sides {m : ℕ} {p : ℝ} (q : B m→ℝ) (hq : 0≤av m p q ∧ av m p q≤1) :
    L p q≤risk p q ∧ R p q≤risk p q ∧ risk p q=max (L p q) (R p q) := by
  have A : 0≤L p q := mul_nonneg (le_max_right ..) (sub_nonneg.mpr hq.2)
  have B : 0≤R p q := mul_nonneg (le_max_right ..) hq.1
  refine ⟨by dsimp [risk];linarith,by dsimp [risk];linarith,?_⟩
  rcases le_total 0 (g p) with h|h
  · have E : L p q=0 := by simp [L,a,max_eq_right (by linarith : -(g p)≤0)]
    simp [risk,E,B]
  · have E : R p q=0 := by simp [R,b,max_eq_right h]
    simp [risk,E,A]
theorem active_compare {m : ℕ} {x y t e : ℝ} (hx : x∈I) (hy : y∈I)
    (ht : 0≤t) (he : 0<e) (hl : e=left m t x) (hr : e=right m t y)
    (f : B m→ℝ) (hf : ∀ c, 0≤f c ∧ f c≤1) : e≤max (L x f) (R y f) := by
  have hu : 0<a x := by
    by_contra na
    have A : a x=0 := le_antisymm (le_of_not_gt na) (le_max_right ..)
    simp [left,L,A] at hl;linarith
  have hv : 0<b y := by
    by_contra nb
    have A : b y=0 := le_antisymm (le_of_not_gt nb) (le_max_right ..)
    simp [right,R,A] at hr;linarith
  have hX : g x<0 := by by_contra! h;simpa [a,max_eq_right (by linarith : -g x≤0)] using hu
  have hY : 0<g y := by by_contra! h;simpa [b,max_eq_right h] using hv
  have xy : x<y := by
    by_contra! h
    rw [g_eval] at hX hY
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hx.1 hy.1)]
  by_contra! h
  have hh := lt_of_le_of_lt (le_max_left ..) h
  have hk := lt_of_le_of_lt (le_max_right ..) h
  rw [hr] at hk
  have k : av m y f < av m y (qfun m t) := (mul_lt_mul_iff_right₀ hv).1 hk
  have H := np m hx.1 xy.le (lt_of_le_of_lt hx.1 xy) (by linarith [hy.2]) ht f hf k.le
  change av m x f ≤ av m x (qfun m t) at H
  rw [hl] at hh
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (sub_le_sub_left H 1) hu.le)) hh
end
end AllCal
