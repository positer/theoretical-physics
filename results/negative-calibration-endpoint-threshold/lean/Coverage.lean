import Exact
namespace UniformTag
open M0031
noncomputable section
-- A sign reversal cannot occur with ≤2 reported flags, in the stated calibration interval.
theorem small_mark_no_flip (n : ℕ) (hn : 3≤n) (w : W n) (hk : (marks n w).length≤2)
    {l u : ℝ} (hl : 0≤l ∧ l≤1/3) (hu : 0≤u ∧ u≤1/3) :
    (0≤gap n l w ∧ 0≤gap n u w) ∨ (gap n l w≤0 ∧ gap n u w≤0) := by
  have hE : marks n w ∉ patterns := by intro h; have:=patterns_length _ h;omega
  have cert (k : ℝ) (hak : 0≤k ∧ k≤1/3) :
      (0≤rawGap 0 (marks n w) ∧ 0≤gap n k w) ∨
      (rawGap 0 (marks n w)<0 ∧ gap n k w≤0) := by
    rw [gap_factors n hn]
    rcases sign_small _ (by omega) hE (12*k) (by linarith [hak.1]) (by linarith [hak.2]) with h|h
    · exact .inl ⟨h.1,mul_nonneg (scale_pos _ hn hak.2 _).le h.2⟩
    · exact .inr ⟨h.1,mul_nonpos_of_nonneg_of_nonpos (scale_pos _ hn hak.2 _).le h.2⟩
  rcases cert l hl with H|H <;> rcases cert u hu with J|J
  · exact .inl ⟨H.2,J.2⟩
  · exact False.elim ((not_lt_of_ge H.1) J.1)
  · exact False.elim ((not_lt_of_ge J.1) H.1)
  · exact .inr ⟨H.2,J.2⟩
theorem risk_exact : (∃ f : W 3 → ℝ, valid f ∧ ∀ l : ℝ, 0≤l → l≤1/3 →
    risk 3 l f-optimalRisk 3 l ≤ 403/21897216) ∧
    (∀ f : W 3 → ℝ, valid f → ∃ l : ℝ, 0≤l ∧ l≤1/3 ∧
      403/21897216 ≤ risk 3 l f-optimalRisk 3 l) := by
  obtain ⟨⟨f,hf,Hf⟩,H⟩:=exact_minimax
  constructor
  · refine ⟨f,hf,?_⟩;intro l hl hu;rw [risk_regret];linarith [Hf l hl hu]
  · intro g hg;obtain ⟨l,hl,hu,Hl⟩:=H g hg
    refine ⟨l,hl,hu,?_⟩;rw [risk_regret];linarith
theorem event_occurs (n : ℕ) (hn : 3≤n) : ∃ w : W n, hit n w := by
  by_contra! h;have H:=event_count n
  have hh (w : W n) : (if hit n w then (1:ℝ) else 0) = 0 := by simp [h w]
  simp_rw [hh] at H
  rw [sum_zero] at H
  exact (ne_of_lt (size_pos n hn)) H
end
end UniformTag
