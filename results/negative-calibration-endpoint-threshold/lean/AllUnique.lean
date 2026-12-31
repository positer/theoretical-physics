import AllGatesBase
namespace AllCal
open M0031 UniformTag CalLaw Set
noncomputable section
theorem count_surj (m k : ℕ) (hk : k≤m) : ∃ c:B m,cnt m c=k := by
  induction m generalizing k with
  | zero => exact ⟨(),by simpa [cnt] using (show 0=k by omega)⟩
  | succ m ih =>
    cases k with
    | zero =>
      obtain ⟨c,H⟩:=ih 0 (Nat.zero_le _)
      exact ⟨(false,c),H⟩
    | succ k =>
      obtain ⟨c,H⟩:=ih k (by omega)
      exact ⟨(true,c),congrArg Nat.succ H⟩
theorem av_strict (m : ℕ) {p : ℝ} (hp : 0<p) (hP : p<1) (f g : B m→ℝ)
    (hab : ∀ c, f c≤g c) (w : B m) (hs : f w<g w) :
    av m p f < av m p g := by
  induction m with
  | zero => cases w; exact hs
  | succ m ih =>
    obtain ⟨b,c⟩:=w;rw [rec_av,rec_av];cases b
    · exact add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left (ih _ _ (fun d=>hab (false,d)) c hs) (by linarith))
        (mul_le_mul_of_nonneg_left (mono_av _ hp.le hP.le _ _ (fun d=>hab (true,d))) hp.le)
    · exact add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left (mono_av _ hp.le hP.le _ _ (fun d=>hab (false,d))) (by linarith))
        (mul_lt_mul_of_pos_left (ih _ _ (fun d=>hab (true,d)) c hs) hp)
theorem strict_t (m : ℕ) {p s t : ℝ} (hp : 0<p) (hP : p<1) (hs : 0≤s)
    (hst : s<t) (ht : t≤m+1) : av m p (qfun m s)<av m p (qfun m t) := by
  let j:=⌊s⌋₊
  have A : (j:ℝ)≤s := Nat.floor_le hs
  have B : s<(j:ℝ)+1 := Nat.lt_floor_add_one _
  have hj : j≤m := by
    by_contra! H
    have H' : (m:ℝ)+1≤(j:ℝ) := by exact_mod_cast H
    linarith
  obtain ⟨c,hc⟩:=count_surj _ _ hj
  apply av_strict m hp hP _ _ (fun d=>ramp_mono hst.le _) c
  change ramp s (cnt m c)<ramp t (cnt m c)
  rw [hc];simp only [ramp]
  rw [min_eq_right (by linarith : s-(j:ℝ)≤1), max_eq_right (by linarith : 0≤s-(j:ℝ))]
  exact (lt_min (by linarith) (by linarith)).trans_le (le_max_right ..)
theorem balance_unique_order (m : ℕ) {s t : ℝ}
    (hs : s∈Icc (0:ℝ) (m+1)) (ht : t∈Icc (0:ℝ) (m+1)) (hst : s<t)
    (hS : lm m s=rm m s) (hT : lm m t=rm m t) : False := by
  obtain ⟨x,hx,y,hy,hpos,xy,_,hY,_,HY,_,_⟩:=balanced_minimax m hs.1 hS
  obtain ⟨z,_,Z,Q⟩:=right_max m t
  have G : 0<b y := lt_of_lt_of_le hY (le_max_left ..)
  have S := strict_t m (lt_of_le_of_lt hx.1 xy) (by linarith [hy.2]) hs.1 hst ht.2
  have K : right m s y<right m t y := mul_lt_mul_of_pos_left S G
  have S' : risk y (qfun m s)=right m s y := by
    have a0 : a y=0 := max_eq_right (by linarith)
    simp [risk,L,a0,right]
  rw [exact_reg m y hy.1 hy.2,S'] at HY
  have L := HY.le.trans_lt (K.trans_le ((Q y hy).trans_eq Z.symm))
  linarith [lm_anti m hst.le]
/-- Unique envelope-balancing count threshold, not uniqueness of all raw decisions. -/
theorem balance_unique (m : ℕ) : ∃! t : ℝ, t∈Icc (0:ℝ) (m+1) ∧ lm m t=rm m t := by
  obtain ⟨t,ht,E⟩:=crossing m
  refine ⟨t,⟨ht,E⟩,?_⟩;rintro s ⟨hs,G⟩
  rcases lt_trichotomy s t with h|h|h
  · exact False.elim (balance_unique_order m hs ht h G E)
  · exact h
  · exact False.elim (balance_unique_order m ht hs h E G)
end
end AllCal
