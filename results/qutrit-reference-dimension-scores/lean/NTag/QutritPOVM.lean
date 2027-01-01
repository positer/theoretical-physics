import NTag.QutritEffect
namespace NTag.Qutrit
noncomputable section
open scoped BigOperators ComplexConjugate
def normFilter {r} (φ:Matrix I3 (Fin r) ℂ) : Fin 1→Matrix I3 (Fin r) ℂ := fun _=>φ
theorem one_filter {r} (φ:Matrix I3 (Fin r) ℂ) (hφ:frob φ=1) : IsFilter (normFilter φ) := by
  intro c
  have h:pull (normFilter φ) c = c 0 • φ := by ext i j : 1; simp [pull,normFilter]
  rw [h,scale_frob,hφ]; simp [en]
theorem one_filter_score {r} (ψ φ:Matrix I3 (Fin r) ℂ) :
    filterScore (normFilter φ) ψ=physicalScore ψ φ := by simp [filterScore,probs,en,normFilter,physicalScore]
def EnsembleScores (r:ℕ) : Set ℝ := {q | ∃ n s:ℕ,∃ w:Fin n→ℝ,∃ ψ:Fin n→Matrix I3 (Fin r) ℂ,
    ∃ f:Fin s→Matrix I3 (Fin r) ℂ,IsFilter f ∧ (∀ i,frob (ψ i)=1) ∧
    (∀ i,0≤w i) ∧ (∑ i,w i)=1 ∧ (∑ i,w i*filterScore f (ψ i))=q}
theorem attain_filter {r} {V:ℝ} (hV:0≤V) (h:IsGreatest (ActualScores r) V) :
    IsGreatest (EnsembleScores r) V := by
  constructor
  · obtain ⟨ψ,φ,hψ,hφ,hv⟩:=h.1
    exact ⟨1,1,fun _=>1,fun _=>ψ,normFilter φ,one_filter φ hφ,fun _=>hψ,
      fun _=>zero_le_one,by simp,by simp [one_filter_score,hv]⟩
  · rintro q ⟨n,s,w,ψ,f,hf,hψ,hw,hs,rfl⟩
    calc
      _ ≤ ∑ i,w i*V := Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (filter_bound V hV h f hf (ψ i) (hψ i)) (hw i))
      _ = V := by rw [←Finset.sum_mul,hs,one_mul]
theorem arbitrary_filter_maxima : IsGreatest (EnsembleScores 1) (7/9) ∧
    IsGreatest (EnsembleScores 2) (17/18) ∧ IsGreatest (EnsembleScores 3) 1 := by
  obtain ⟨h,j,k⟩:=qutrit_pure_test_maxima
  exact ⟨attain_filter (by norm_num) h,attain_filter (by norm_num) j,attain_filter (by norm_num) k⟩
end
end NTag.Qutrit
