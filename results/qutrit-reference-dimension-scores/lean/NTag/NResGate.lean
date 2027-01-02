import NTag.NResLift
import NTag.NResFilter
import NTag.NResAttain
namespace NTag.Qutrit.Res
noncomputable section
open scoped BigOperators
theorem all_max {t:ℝ} (ht:0≤t) :
 IsGreatest (RSet 1 t) (val1 t) ∧ IsGreatest (RSet 2 t) (val2 t) ∧ IsGreatest (RSet 3 t) (2/3+t) := by
  obtain ⟨h1,h2,h3⟩:=canonical_normalized
  constructor
  · apply lift_max ht (val1_nonneg _) ⟨?_,?_⟩
    · obtain ⟨ψ,φ,k,l,h⟩:=pair_value ht (0:Fin 1) 0
      simp at h
      unfold val1 spec
      rcases le_total ((1+c t)/2) (7/9+t) with hA|hA
      · rw [max_eq_right hA]
        rcases le_total 1 (7/9+t) with hb|hb
        · rw [max_eq_right hb];exact ⟨oneIn,oneIn,h1,h1,by linarith [one_uniform t]⟩
        · rw [max_eq_left hb];exact ⟨basis 1 0,basis 1 0,basis_norm ..,basis_norm ..,by linarith [basis_value 1 0 t]⟩
      · rw [max_eq_left hA]
        rcases le_total 1 ((1+c t)/2) with hb|hb
        · rw [max_eq_right hb];exact ⟨ψ,φ,k,l,by linarith⟩
        · rw [max_eq_left hb];exact ⟨basis 1 0,basis 1 0,basis_norm ..,basis_norm ..,by linarith [basis_value 1 0 t]⟩
    · rintro _ ⟨ψ,φ,hψ,hφ,rfl⟩;exact one_pure_upper ht _ _ hψ hφ
  constructor
  · apply lift_max ht (val2_nonneg ht) ⟨?_,?_⟩
    · unfold val2;rcases le_total (1/3+c t/2) (11/18+t) with hh|hh
      · rw [max_eq_right hh];exact ⟨twoIn,twoIn,h2,h2,by linarith [two_witness t]⟩
      · rw [max_eq_left hh];obtain ⟨ψ,φ,k,l,h⟩:=pair_value ht (0:Fin 2) 1
        norm_num at h;exact ⟨ψ,φ,k,l,by linarith⟩
    · rintro _ ⟨ψ,φ,hψ,hφ,rfl⟩;exact two_pure_upper ht _ _ hψ hφ
  · apply lift_max ht (by linarith) ⟨⟨threeIn,threeIn,h3,h3,three_witness t⟩,?_⟩
    rintro _ ⟨ψ,φ,hψ,hφ,rfl⟩
    have H:=overlap_le _ _ hψ hφ
    have hO:0≤off (xmat ψ φ):=by
      unfold off; apply Finset.sum_nonneg;intro i _;apply Finset.sum_nonneg;intro j _;split <;> first | exact le_rfl | exact Complex.normSq_nonneg _
    unfold tauScore
    nlinarith [mul_nonneg ht (Complex.normSq_nonneg (pos (xmat ψ φ))), mul_nonneg ht (sub_nonneg.mpr H)]
end
end NTag.Qutrit.Res
