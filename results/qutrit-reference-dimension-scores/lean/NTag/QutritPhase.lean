import NTag.QutritReadout
namespace NTag.Qutrit
noncomputable section
open scoped BigOperators ComplexConjugate
theorem scale_frob {m n} (z:ℂ) (ψ:Matrix (Fin m) (Fin n) ℂ) :
    frob (z • ψ)=Sq z * frob ψ := by
  simp [frob,Sq, Finset.mul_sum]
theorem scale_xmat {r} (z:ℂ) (ψ φ:Matrix I3 (Fin r) ℂ) :
    xmat (z • ψ) φ=z • xmat ψ φ := by simp [xmat,Matrix.smul_mul]
theorem scale_trace (z:ℂ) (X:Matrix I3 I3 ℂ) : tr0 (z • X)=z*tr0 X := by simp [tr0,Finset.mul_sum]
theorem scale_mom (d:I3→ℂ) (z:ℂ) (X:Matrix I3 I3 ℂ) :
    (∑ i,d i*(z • X) i i)=z*(∑ i,d i*X i i) := by
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; simp; ring
theorem phase_score (z:ℂ) (X:Matrix I3 I3 ℂ) (hz:Sq z=1) :
    score (z • X)=score X := by
  rw [score_eq, score_eq,scale_trace,scale_frob]
  simp only [pos,neg,scale_mom,map_mul,hz,one_mul]
theorem has_phase (z:ℂ) : ∃ u:ℂ, Sq u=1 ∧ u*z=(‖z‖:ℂ) := by
  by_cases hz : z=0
  · exact ⟨1,by simp [Sq],by simp [hz]⟩
  have hn : ‖z‖≠0 := norm_ne_zero_iff.mpr hz
  refine ⟨star z/(‖z‖:ℂ),?_,?_⟩
  · simp [Sq, Complex.normSq_eq_norm_sq, norm_div,hn]
  · calc _ = (z * star z)/(‖z‖:ℂ) := by ring
         _ = (‖z‖:ℂ) := by
           rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
           field_simp
def ActualScores (r:ℕ) : Set ℝ :=
  {q | ∃ ψ φ:Matrix I3 (Fin r) ℂ, frob ψ=1 ∧ frob φ=1 ∧ physicalScore ψ φ=q}
theorem full_scores (r:ℕ) : ActualScores r=Scores r := by
  ext q
  constructor
  · rintro ⟨ψ,φ,hψ,hφ,hq⟩
    obtain ⟨u,hu,ht⟩:=has_phase (tr0 (xmat ψ φ))
    exact ⟨u • ψ,φ,by rw [scale_frob,hu,hψ,one_mul],hφ,
      ⟨_,by rw [scale_xmat,scale_trace,ht]⟩,
      by rw [scale_xmat,phase_score _ _ hu,←physical_score,hq]⟩
  · rintro ⟨ψ,φ,hψ,hφ,_,hq⟩
    exact ⟨ψ,φ,hψ,hφ,(physical_score _ _).trans hq⟩
theorem qutrit_pure_test_maxima : IsGreatest (ActualScores 1) (7/9) ∧
    IsGreatest (ActualScores 2) (17/18) ∧ IsGreatest (ActualScores 3) 1 := by
  simpa only [full_scores] using score_maxima
end
end NTag.Qutrit
