import AllGatesBase
namespace AllCal
open M0031 UniformTag CalLaw Set
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.constructorNameAsVariable false
theorem left14_upper (p : ℝ) (hp : p∈I) : left 14 1 p ≤ 527/200 := by
  have hstart : 0≤p := hp.1
  by_cases H0 : p≤(1/96:ℝ)
  · exact (lbox 14 (l:=0) (by norm_num) hstart H0 (by norm_num)).trans (by norm_num [a,g_eval])
  by_cases H1 : p≤(3/192:ℝ)
  · exact (lbox 14 (l:=(2/192:ℝ)) (by norm_num) (by linarith) H1 (by norm_num)).trans (by norm_num [a,g_eval])
  by_cases H2 : p≤(4/192:ℝ)
  · exact (lbox 14 (l:=(3/192:ℝ)) (by norm_num) (by linarith) H2 (by norm_num)).trans (by norm_num [a,g_eval])
  by_cases H3 : p≤(9/384:ℝ)
  · exact (lbox 14 (l:=(8/384:ℝ)) (by norm_num) (by linarith) H3 (by norm_num)).trans (by norm_num [a,g_eval])
  by_cases H4 : p≤(19/768:ℝ)
  · exact (lbox 14 (l:=(18/768:ℝ)) (by norm_num) (by linarith) H4 (by norm_num)).trans (by norm_num [a,g_eval])
  by_cases H5 : p≤(20/768:ℝ)
  · exact (lbox 14 (l:=(19/768:ℝ)) (by norm_num) (by linarith) H5 (by norm_num)).trans (by norm_num [a,g_eval])
  by_cases H6 : p≤(41/1536:ℝ)
  · exact (lbox 14 (l:=(40/1536:ℝ)) (by norm_num) (by linarith) H6 (by norm_num)).trans (by norm_num [a,g_eval])
  by_cases H7 : p≤(42/1536:ℝ)
  · exact (lbox 14 (l:=(41/1536:ℝ)) (by norm_num) (by linarith) H7 (by norm_num)).trans (by norm_num [a,g_eval])
  by_cases H8 : p≤(43/1536:ℝ)
  · exact (lbox 14 (l:=(42/1536:ℝ)) (by norm_num) (by linarith) H8 (by norm_num)).trans (by norm_num [a,g_eval])
  by_cases H9 : p≤(44/1536:ℝ)
  · exact (lbox 14 (l:=(43/1536:ℝ)) (by norm_num) (by linarith) H9 (by norm_num)).trans (by norm_num [a,g_eval])
  by_cases H10 : p≤(45/1536:ℝ)
  · exact (lbox 14 (l:=(44/1536:ℝ)) (by norm_num) (by linarith) H10 (by norm_num)).trans (by norm_num [a,g_eval])
  by_cases H11 : p≤(46/1536:ℝ)
  · exact (lbox 14 (l:=(45/1536:ℝ)) (by norm_num) (by linarith) H11 (by norm_num)).trans (by norm_num [a,g_eval])
  by_cases H12 : p≤(47/1536:ℝ)
  · exact (lbox 14 (l:=(46/1536:ℝ)) (by norm_num) (by linarith) H12 (by norm_num)).trans (by norm_num [a,g_eval])
  by_cases H13 : p≤(48/1536:ℝ)
  · exact (lbox 14 (l:=(47/1536:ℝ)) (by norm_num) (by linarith) H13 (by norm_num)).trans (by norm_num [a,g_eval])
  by_cases H14 : p≤(49/1536:ℝ)
  · exact (lbox 14 (l:=(48/1536:ℝ)) (by norm_num) (by linarith) H14 (by norm_num)).trans (by norm_num [a,g_eval])
  by_cases H15 : p≤(50/1536:ℝ)
  · exact (lbox 14 (l:=(49/1536:ℝ)) (by norm_num) (by linarith) H15 (by norm_num)).trans (by norm_num [a,g_eval])
  by_cases H16 : p≤(51/1536:ℝ)
  · exact (lbox 14 (l:=(50/1536:ℝ)) (by norm_num) (by linarith) H16 (by norm_num)).trans (by norm_num [a,g_eval])
  by_cases H17 : p≤(52/1536:ℝ)
  · exact (lbox 14 (l:=(51/1536:ℝ)) (by norm_num) (by linarith) H17 (by norm_num)).trans (by norm_num [a,g_eval])
  by_cases H18 : p≤(27/768:ℝ)
  · exact (lbox 14 (l:=(26/768:ℝ)) (by norm_num) (by linarith) H18 (by norm_num)).trans (by norm_num [a,g_eval])
  by_cases H19 : p≤(28/768:ℝ)
  · exact (lbox 14 (l:=(27/768:ℝ)) (by norm_num) (by linarith) H19 (by norm_num)).trans (by norm_num [a,g_eval])
  by_cases H20 : p≤(15/384:ℝ)
  · exact (lbox 14 (l:=(14/384:ℝ)) (by norm_num) (by linarith) H20 (by norm_num)).trans (by norm_num [a,g_eval])
  by_cases H21 : p≤(16/384:ℝ)
  · exact (lbox 14 (l:=(15/384:ℝ)) (by norm_num) (by linarith) H21 (by norm_num)).trans (by norm_num [a,g_eval])
  by_cases H22 : p≤(9/192:ℝ)
  · exact (lbox 14 (l:=(8/192:ℝ)) (by norm_num) (by linarith) H22 (by norm_num)).trans (by norm_num [a,g_eval])
  by_cases H23 : p≤(10/192:ℝ)
  · exact (lbox 14 (l:=(9/192:ℝ)) (by norm_num) (by linarith) H23 (by norm_num)).trans (by norm_num [a,g_eval])
  by_cases H24 : p≤(6/96:ℝ)
  · exact (lbox 14 (l:=(5/96:ℝ)) (by norm_num) (by linarith) H24 (by norm_num)).trans (by norm_num [a,g_eval])
  by_cases H25 : p≤(4/48:ℝ)
  · exact (lbox 14 (l:=(3/48:ℝ)) (by norm_num) (by linarith) H25 (by norm_num)).trans (by norm_num [a,g_eval])
  by_cases H26 : p≤(2/12:ℝ)
  · exact (lbox 14 (l:=(1/12:ℝ)) (by norm_num) (by linarith) H26 (by norm_num)).trans (by norm_num [a,g_eval])
  exfalso;linarith [hp.2]
theorem right15_upper (p : ℝ) (hp : p∈I) : right 15 1 p ≤ 13/5 := by
  have hstart : 0≤p := hp.1
  by_cases H0 : p≤(1/24:ℝ)
  · exact (rbox 15 (l:=0) (by norm_num) hstart H0 (by norm_num)).trans (by norm_num [b,g_eval])
  by_cases H1 : p≤(3/48:ℝ)
  · exact (rbox 15 (l:=(2/48:ℝ)) (by norm_num) (by linarith) H1 (by norm_num)).trans (by norm_num [b,g_eval])
  by_cases H2 : p≤(4/48:ℝ)
  · exact (rbox 15 (l:=(3/48:ℝ)) (by norm_num) (by linarith) H2 (by norm_num)).trans (by norm_num [b,g_eval])
  by_cases H3 : p≤(9/96:ℝ)
  · exact (rbox 15 (l:=(8/96:ℝ)) (by norm_num) (by linarith) H3 (by norm_num)).trans (by norm_num [b,g_eval])
  by_cases H4 : p≤(10/96:ℝ)
  · exact (rbox 15 (l:=(9/96:ℝ)) (by norm_num) (by linarith) H4 (by norm_num)).trans (by norm_num [b,g_eval])
  by_cases H5 : p≤(21/192:ℝ)
  · exact (rbox 15 (l:=(20/192:ℝ)) (by norm_num) (by linarith) H5 (by norm_num)).trans (by norm_num [b,g_eval])
  by_cases H6 : p≤(22/192:ℝ)
  · exact (rbox 15 (l:=(21/192:ℝ)) (by norm_num) (by linarith) H6 (by norm_num)).trans (by norm_num [b,g_eval])
  by_cases H7 : p≤(23/192:ℝ)
  · exact (rbox 15 (l:=(22/192:ℝ)) (by norm_num) (by linarith) H7 (by norm_num)).trans (by norm_num [b,g_eval])
  by_cases H8 : p≤(24/192:ℝ)
  · exact (rbox 15 (l:=(23/192:ℝ)) (by norm_num) (by linarith) H8 (by norm_num)).trans (by norm_num [b,g_eval])
  by_cases H9 : p≤(25/192:ℝ)
  · exact (rbox 15 (l:=(24/192:ℝ)) (by norm_num) (by linarith) H9 (by norm_num)).trans (by norm_num [b,g_eval])
  by_cases H10 : p≤(26/192:ℝ)
  · exact (rbox 15 (l:=(25/192:ℝ)) (by norm_num) (by linarith) H10 (by norm_num)).trans (by norm_num [b,g_eval])
  by_cases H11 : p≤(27/192:ℝ)
  · exact (rbox 15 (l:=(26/192:ℝ)) (by norm_num) (by linarith) H11 (by norm_num)).trans (by norm_num [b,g_eval])
  by_cases H12 : p≤(28/192:ℝ)
  · exact (rbox 15 (l:=(27/192:ℝ)) (by norm_num) (by linarith) H12 (by norm_num)).trans (by norm_num [b,g_eval])
  by_cases H13 : p≤(15/96:ℝ)
  · exact (rbox 15 (l:=(14/96:ℝ)) (by norm_num) (by linarith) H13 (by norm_num)).trans (by norm_num [b,g_eval])
  by_cases H14 : p≤(16/96:ℝ)
  · exact (rbox 15 (l:=(15/96:ℝ)) (by norm_num) (by linarith) H14 (by norm_num)).trans (by norm_num [b,g_eval])
  exfalso;linarith [hp.2]
theorem gate14 : lm 14 1 < rm 14 1 := by
  obtain ⟨x,hx,H,_⟩:=left_max 14 1;obtain ⟨y,_,G,W⟩:=right_max 14 1
  have L:=left14_upper x hx
  have V:=W (2/15) (by constructor <;> norm_num)
  have K : 527/200 < right 14 1 (2/15) := by norm_num [right,R,av1,b,g_eval]
  rw [H,G]; exact L.trans_lt (K.trans_le V)
theorem gate15 : rm 15 1 < lm 15 1 := by
  obtain ⟨y,hy,H,_⟩:=right_max 15 1;obtain ⟨x,_,G,W⟩:=left_max 15 1
  have T:=right15_upper y hy
  have V:=W (3/100) (by constructor <;> norm_num)
  have K : 13/5 < left 15 1 (3/100) := by norm_num [left,L,av1,a,g_eval]
  rw [H,G];exact T.trans_lt (K.trans_le V)
theorem gate15upper : lm 15 2 < rm 15 2 := by
  obtain ⟨x,hx,H,_⟩:=left_max 15 2;obtain ⟨y,_,G,W⟩:=right_max 15 2
  have V:=W (1/6) (by constructor <;> norm_num)
  have K : 7 < right 15 2 (1/6) := by norm_num [right,R,show 15=14+1 by rfl,av2,b,g_eval]
  have le1 : left 15 2 x ≤ left 15 1 x :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left (av_mono_t 15 hx (by norm_num : (1:ℝ)≤2)) 1) (le_max_right ..)
  have M : left 15 1 x ≤ 7 := by
    by_cases h : x≤1/25
    · exact (lbox 15 (l:=0) (by norm_num) hx.1 h (by norm_num)).trans (by norm_num [a,g_eval])
    · exact (lbox 15 (l:=1/25) (by norm_num) (le_of_not_ge h) hx.2 (by norm_num)).trans (by norm_num [a,g_eval])
  rw [H,G];exact (le1.trans M).trans_lt (K.trans_le V)
theorem signs_all_m (m : ℕ) : (m≤14 → lm m 1 < rm m 1) ∧ (15≤m → rm m 1 < lm m 1) := by
  constructor
  · intro h;exact (m_directions h).1.trans_lt (gate14.trans_le (m_directions h).2)
  · intro h;exact (m_directions h).2.trans_lt (gate15.trans_le (m_directions h).1)
/-- Every balanced threshold is in the same first count cell through 14; at 15
    it switches strictly into the second cell. Beyond 15 it never returns. -/
theorem actual_gate (m : ℕ) {t : ℝ} (h : lm m t=rm m t) :
    (m≤14 → t<1) ∧ (15≤m → 1<t) ∧ (m=15 → t<2) := by
  constructor
  · intro hn;by_contra! ht
    have z := (lm_anti m ht).trans_lt (((signs_all_m m).1 hn).trans_le (rm_mono m ht))
    linarith
  constructor
  · intro hn;by_contra! ht
    have z := (rm_mono m ht).trans_lt (((signs_all_m m).2 hn).trans_le (lm_anti m ht))
    linarith
  · rintro rfl;by_contra! ht
    have z := (lm_anti 15 ht).trans_lt (gate15upper.trans_le (rm_mono 15 ht));linarith
end
end AllCal
