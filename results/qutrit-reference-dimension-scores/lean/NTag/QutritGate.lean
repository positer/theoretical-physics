import NTag.QutritRank
import NTag.QutritWitness
namespace NTag.Qutrit
noncomputable section
open scoped BigOperators ComplexConjugate
theorem self_trace {r} (x:Matrix I3 (Fin r) ℂ) : tr0 (xmat x x)=(frob x:ℂ) := by
  simp [tr0,xmat_entry,frob,Sq,Complex.star_def,Complex.mul_conj]
theorem three_upper {r} (ψ φ:Matrix I3 (Fin r) ℂ) (hψ:frob ψ=1) (hφ:frob φ=1) :
    score (xmat ψ φ)≤1 := by
  have h:=overlap_le _ _ hψ hφ
  have h0:∀ X:Matrix I3 I3 ℂ, 0≤off X := fun X=> Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=> by split <;> simp [Sq,Complex.normSq_nonneg]
  unfold score; linarith [Complex.normSq_nonneg (pos (xmat ψ φ)),h0 (xmat ψ φ)]
theorem canonical_normalized : frob oneIn=1 ∧ frob twoIn=1 ∧ frob threeIn=1 := by
  have solve {r} (x:Matrix I3 (Fin r) ℂ) (b:ℝ) (h:xmat x x=modelDensity (1/3) b) : frob x=1 := by
    have e:=self_trace x
    rw [h] at e
    norm_num [tr0,modelDensity,Fin.sum_univ_three] at e
    exact_mod_cast e.symm
  exact ⟨solve _ _ one_density,solve _ _ two_density,solve _ _ three_density⟩
/-- The class of normalized pure input/test pairs with real transition amplitude;
the global phase never affects probabilities. -/
def Scores (r:ℕ) : Set ℝ :=
  {q | ∃ ψ φ:Matrix I3 (Fin r) ℂ, frob ψ=1 ∧ frob φ=1 ∧
    (∃ t:ℝ,tr0 (xmat ψ φ)=(t:ℂ)) ∧ score (xmat ψ φ)=q}
theorem score_maxima : IsGreatest (Scores 1) (7/9) ∧ IsGreatest (Scores 2) (17/18) ∧
    IsGreatest (Scores 3) 1 := by
  obtain ⟨h1,h2,h3⟩:=canonical_normalized
  obtain ⟨s1,s2,s3⟩:=achieved
  refine ⟨⟨⟨oneIn,oneIn,h1,h1,⟨_,self_trace _⟩,s1⟩,?_⟩,
    ⟨⟨twoIn,twoIn,h2,h2,⟨_,self_trace _⟩,s2⟩,?_⟩,
    ⟨⟨threeIn,threeIn,h3,h3,⟨_,self_trace _⟩,s3⟩,?_⟩⟩
  · rintro q ⟨ψ,φ,hψ,hφ,⟨t,ht⟩,rfl⟩; exact one_upper _ _ hψ hφ t ht
  · rintro q ⟨ψ,φ,hψ,hφ,⟨t,ht⟩,rfl⟩; exact two_upper _ _ hψ hφ t ht
  · rintro q ⟨ψ,φ,hψ,hφ,_,rfl⟩; exact three_upper _ _ hψ hφ
end
end NTag.Qutrit
