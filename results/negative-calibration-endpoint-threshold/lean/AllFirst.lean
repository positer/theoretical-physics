import AllGates
import AllUnique
namespace AllCal
open M0031 UniformTag CalLaw Set
noncomputable section
theorem ramp_split (t : ℝ) (ht : 0≤t) (k : ℕ) :
    ramp t k = (if k<⌊t⌋₊ then 1 else if k=⌊t⌋₊ then t-(⌊t⌋₊:ℝ) else 0) := by
  rcases lt_trichotomy k ⌊t⌋₊ with h|rfl|h
  · simp [h,ramp_low ht h]
  · simp [ramp,min_eq_right (by linarith [Nat.lt_floor_add_one t] : t-(⌊t⌋₊:ℝ)≤1),
      max_eq_right (sub_nonneg.mpr (Nat.floor_le ht))]
  · simp [not_lt.mpr h.le,ne_of_gt h,ramp_high t h]
theorem interior (m : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) (m+1)) (h : lm m t=rm m t) :
  0<t ∧ t<m+1 := by
  obtain ⟨x,hx,y,hy,pos,_,_,_,_,_,_,_⟩:=balanced_minimax m ht.1 h
  constructor
  · by_contra! hn;have T:=le_antisymm hn ht.1;subst t
    obtain ⟨_,_,G,_⟩:=right_max m 0;simp [right,R,zero_av] at G;linarith
  · by_contra! hn;have T:=le_antisymm ht.2 hn;subst t
    obtain ⟨_,_,G,_⟩:=left_max m ((m:ℝ)+1);simp [left,L,top_av] at G;linarith
theorem av_first_cell (m : ℕ) {t : ℝ} (ht : 0≤t) (hT : t≤1) (p : ℝ) :
    av m p (qfun m t)=t*(1-p)^m := by
  rw [←av1,←scale_av]
  congr 1;funext c;unfold qfun
  cases cnt m c with
  | zero => simp [ramp,min_eq_right hT,max_eq_right ht]
  | succ k =>
    rw [ramp1succ,mul_zero]
    apply max_eq_left;apply (min_le_right ..).trans
    push_cast;linarith [Nat.cast_nonneg (α:=ℝ) k]
theorem r_first (m : ℕ) {t : ℝ} (ht : 0≤t) (hT : t≤1) :
  rm m t=t*rm m 1 := by
  have E (p : ℝ) : right m t p=t*right m 1 p := by simp [right,R,av_first_cell _ ht hT,av1];ring
  obtain ⟨x,hx,H,Q⟩:=right_max m t;obtain ⟨y,hy,G,W⟩:=right_max m 1
  rw [H,G,E]
  exact le_antisymm (mul_le_mul_of_nonneg_left (W x hx) ht)
    (by simpa only [E] using Q y hy)
def quotient (m : ℕ) (p : ℝ) := a p/(rm m 1 + a p*(1-p)^m)
theorem Bpos (m : ℕ) : 0<rm m 1 := by
  obtain ⟨y,_,G,Q⟩:=right_max m 1
  have H:=Q (1/6) (by constructor <;> norm_num)
  apply (lt_of_lt_of_le _ H).trans_eq G.symm
  simp [right,R,av1,b,g_eval]
  positivity
/-- Exact optimization on the first cell (all 0..14): peak of a single known
    scalar rational function gives the balanced threshold t. -/
theorem first_formula (m : ℕ) (hm : m≤14) {t : ℝ} (ht : t∈Icc (0:ℝ) (m+1))
    (E : lm m t=rm m t) :
    lm m t=t*rm m 1 ∧ (∀ p∈I,quotient m p≤t) ∧ ∃ x∈I,quotient m x=t := by
  have hT : t≤1 := ((actual_gate m E).1 hm).le
  have EQ:=E.trans (r_first m ht.1 hT)
  obtain ⟨x,hx,H,Q⟩:=left_max m t
  have D (p : ℝ) (hp : p∈I) : 0<rm m 1+a p*(1-p)^m := by
    apply add_pos_of_pos_of_nonneg (Bpos m)
    exact mul_nonneg (le_max_right ..) (pow_nonneg (by linarith [hp.2]) _)
  have F (p : ℝ) : left m t p=a p*(1-t*(1-p)^m) := by rw [left,L,av_first_cell _ ht.1 hT]
  refine ⟨EQ,?_,x,hx,?_⟩
  · intro p hp;unfold quotient;apply (div_le_iff₀ (D p hp)).2
    have K:=((Q p hp).trans_eq H.symm).trans_eq EQ;rw [F] at K;nlinarith only [K]
  · unfold quotient;apply (div_eq_iff (D x hx).ne').2
    have K:=H.symm.trans EQ;rw [F] at K;nlinarith only [K]
end
end AllCal
