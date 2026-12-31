import AllMinimax
namespace AllCal
open M0031 UniformTag CalLaw Set
noncomputable section
theorem ramp_mono {s t : ℝ} (hs : s≤t) (k : ℕ) : ramp s k≤ramp t k :=
  max_le_max_left _ (min_le_min_left _ (sub_le_sub_right hs _))
theorem av_mono_t (m : ℕ) {p s t : ℝ} (hp : p∈I) (h : s≤t) :
  av m p (qfun m s)≤av m p (qfun m t) :=
  mono_av m hp.1 (by linarith [hp.2]) _ _ (fun c=>ramp_mono h (cnt m c))
theorem lm_anti (m : ℕ) : Antitone (lm m) := by
  intro s t h
  obtain ⟨x,hx,H,_⟩:=left_max m t
  obtain ⟨y,_,G,W⟩:=left_max m s
  rw [H,G]; apply le_trans _ (W x hx)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (av_mono_t m hx h) 1) (le_max_right ..)
theorem rm_mono (m : ℕ) : Monotone (rm m) := by
  intro s t h
  obtain ⟨x,hx,H,_⟩:=right_max m s
  obtain ⟨y,_,G,W⟩:=right_max m t
  rw [H,G];apply le_trans _ (W x hx)
  exact mul_le_mul_of_nonneg_left (av_mono_t m hx h) (le_max_right ..)
theorem ramp1succ (k : ℕ) : ramp 1 (k+1)=0 := by
  apply max_eq_left;apply (min_le_right ..).trans;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) k]
theorem ramp2succ (k : ℕ) : ramp 2 (k+1)=ramp 1 k := by
  unfold ramp;push_cast;ring_nf
theorem av1 (m : ℕ) (p : ℝ) : av m p (qfun m 1)=(1-p)^m := by
  induction m with
  | zero => norm_num [av,E,qfun,cnt,ramp]
  | succ m ih =>
    rw [rec_av];change (1-p)*av m p (qfun m 1) +
      p*av m p (fun c=>ramp 1 (cnt m c+1))=_
    simp only [ramp1succ,const_av,ih,pow_succ];ring
theorem av2 (m : ℕ) (p : ℝ) : av (m+1) p (qfun (m+1) 2)=(1-p)^m*(1+m*p) := by
  induction m with
  | zero => norm_num [av,E,qfun,cnt,ramp,mean,flag,Fintype.sum_bool]
  | succ m ih =>
    rw [rec_av];change (1-p)*av (m+1) p (qfun (m+1) 2)+
      p*av (m+1) p (fun c=>ramp 2 (cnt (m+1) c+1))=_
    simp only [ramp2succ];change (1-p)*av (m+1) p (qfun (m+1) 2)+p*av (m+1) p (qfun (m+1) 1)=_
    rw [ih,av1,pow_succ];push_cast;ring
theorem amono {x y : ℝ} (hx : 0≤x) (hy : x≤y) : a y≤a x ∧ b x≤b y := by
  have E : g x≤g y := by simp only [g_eval];nlinarith [mul_nonneg (sub_nonneg.mpr hy) (by linarith : 0≤y+x)]
  exact ⟨max_le_max_right _ (neg_le_neg E),max_le_max_right _ E⟩
theorem lbox (m : ℕ) {l h p : ℝ} (hl : 0≤l) (hlp : l≤p) (hph : p≤h) (hh : h≤1) :
    left m 1 p ≤ a l*(1-(1-h)^m) := by
  rw [left,L,av1]
  have V : (1-p)^m≤1 := pow_le_one₀ (by linarith) (by linarith)
  exact mul_le_mul (amono hl hlp).1 (sub_le_sub_left (pow_le_pow_left₀ (by linarith) (by linarith) m) 1)
    (by linarith) (le_max_right ..)
theorem rbox (m : ℕ) {l h p : ℝ} (hl : 0≤l) (hlp : l≤p) (hph : p≤h) (hh : h≤1) :
    right m 1 p ≤ b h*(1-l)^m := by
  rw [right,R,av1]
  exact mul_le_mul (amono (by linarith) hph).2 (pow_le_pow_left₀ (by linarith) (by linarith) m)
    (pow_nonneg (by linarith) _) (le_max_right ..)
theorem m_directions {m n : ℕ} (h : m≤n) :
    lm m 1 ≤ lm n 1 ∧ rm n 1 ≤ rm m 1 := by
  have E (p : ℝ) (hp : p∈I) : (1-p)^n ≤ (1-p)^m :=
    pow_le_pow_of_le_one (by linarith [hp.2]) (by linarith [hp.1]) h
  obtain ⟨x,hx,X,_⟩:=left_max m 1;obtain ⟨_,_,Y,Q⟩:=left_max n 1
  obtain ⟨z,hz,Z,_⟩:=right_max n 1;obtain ⟨_,_,W,G⟩:=right_max m 1
  constructor
  · rw [X,Y];apply le_trans _ (Q x hx);simp only [left,L,av1]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (E x hx) 1) (le_max_right ..)
  · rw [Z,W];apply le_trans _ (G z hz);simp only [right,R,av1]
    exact mul_le_mul_of_nonneg_left (E z hz) (le_max_right ..)
end
end AllCal
