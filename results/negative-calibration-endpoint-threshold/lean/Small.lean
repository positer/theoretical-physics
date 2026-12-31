import Oracle
namespace UniformTag
open M0031
noncomputable section
def raw (D : Cell → ℝ) (t : ℝ) (L : List Cell) := (L.map fun c => 48*D c+t).prod
def rawGap (t : ℝ) (L : List Cell) := raw P t L - raw Q t L
theorem product_factor (D : Cell → ℝ) (n : ℕ) (hn : 3≤n) (l : ℝ) (L : List Cell) :
    (L.map (fun c=>law D n l (true,c))).prod =
      ((1/(48*(n:ℝ)))^L.length)*raw D (12*l) L := by
  induction L with
  | nil => simp [raw]
  | cons a L ih =>
    simp only [List.map_cons,List.prod_cons,law_entry D hn l a,ih,List.length_cons,pow_succ]
    simp only [raw,List.map_cons,List.prod_cons];ring
def scale (n : ℕ) (l : ℝ) (k : ℕ) := back n l^(n-k)*(1/(48*(n:ℝ)))^k
theorem gap_factors (n : ℕ) (hn : 3≤n) (l : ℝ) (w : W n) :
    gap n l w = scale n l (marks n w).length * rawGap (12*l) (marks n w) := by
  rw [gap,weight_marks _ _ (fun c => (law_entry P hn l c).1),
    weight_marks _ _ (fun c => (law_entry Q hn l c).1),product_factor P n hn,product_factor Q n hn]
  unfold rawGap scale;ring
theorem scale_pos (n : ℕ) (hn : 3≤n) {l : ℝ} (hl : l ≤ 1/3) (k : ℕ) :
    0 < scale n l k := by
  have H : (3:ℝ)≤n := by exact_mod_cast hn
  have Hn : (0:ℝ)<n := by linarith
  have h : (1+l)/(n:ℝ)<1 := (div_lt_one Hn).2 (by linarith)
  unfold scale back;positivity [sub_pos.mpr h]
set_option maxHeartbeats 2000000 in
theorem sign_small (L : List Cell) (hL : L.length≤3) (he : L ∉ patterns)
    (t : ℝ) (ht : 0≤t) (hu : t≤4) :
    (0≤rawGap 0 L ∧ 0≤rawGap t L) ∨ (rawGap 0 L<0 ∧ rawGap t L≤0) := by
  have hs := sq_nonneg t
  have hm := mul_nonneg ht (sub_nonneg.mpr hu)
  rcases L with _|⟨⟨a,b⟩,L⟩
  · norm_num [rawGap,raw]
  · cases a <;> cases b <;> rcases L with _|⟨⟨c,d⟩,L⟩
    all_goals try (solve | norm_num [rawGap,raw,P,Q] <;> linarith)
    all_goals cases c <;> cases d <;> rcases L with _|⟨⟨e,g⟩,L⟩
    all_goals try (solve | norm_num [rawGap,raw,P,Q] <;> linarith)
    all_goals cases e <;> cases g <;> rcases L with _|⟨tail,rest⟩
    all_goals try (solve | simp only [List.length_cons] at hL; omega)
    all_goals try (solve | exact False.elim (he (by decide)))
    all_goals norm_num [rawGap,raw,P,Q] <;> nlinarith
end
end UniformTag
