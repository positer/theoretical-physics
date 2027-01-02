import NTag.NResPairCore
import NTag.NResTwo
namespace NTag.Qutrit.Res
noncomputable section
open scoped BigOperators ComplexConjugate
theorem form_pair {t:ℝ} (ht:0≤t) :
 ∃ u:ℂ,Sq u=1 ∧ form t ![1/2,star u/2,0]=(1+c t)/2 := by
  obtain ⟨s,hs,he⟩:=has_phase (star (a t))
  refine ⟨s,hs,?_⟩
  have h:=cc_abs ht (0:I3) (1:I3)
  norm_num [cc] at h
  have H:s*star (a t)=(c t:ℂ):=by simpa [h,Complex.star_def] using he
  have HH:=congrArg star H
  simp only [star_mul',Complex.star_def,Complex.conj_ofReal] at HH
  have U:s*star s=1:=by rw [Complex.star_def,Complex.mul_conj,hs];norm_num
  apply Complex.ofReal_inj.mp
  rw [form_kernel]
  norm_num [map_ofNat,cc,Fin.sum_univ_three,star_div₀,Complex.star_def,Complex.conj_ofReal] at H HH U ⊢
  linear_combination (H+HH+U)/4
theorem pair_value {t:ℝ} (ht:0≤t) {r:ℕ} (j k:Fin r) :
 ∃ ψ φ: Matrix I3 (Fin r) ℂ, frob ψ=1 ∧ frob φ=1 ∧
 tauScore t (xmat ψ φ)=(1+c t)/2-(if j=k then 1 else 1/2)/3 := by
  obtain ⟨s,hs,h⟩:=form_pair ht
  refine ⟨pair j k 1,pair j k s,pair_norm j k 1 (by simp [Sq]),pair_norm j k s hs,?_⟩
  rw [form_score,pair_x]
  have diag: (fun i:I3 => (![![1/2,if j=k then star s/2 else 0,0],![if j=k then 1/2 else 0,star s/2,0],![0,0,0]] : Matrix I3 I3 ℂ) i i)= ![1/2,star s/2,0]:=by funext i;fin_cases i <;>rfl
  rw [diag,h];congr 2
  by_cases h:j=k <;> norm_num [h,frob,Fin.sum_univ_three,Complex.star_def,Sq,map_div₀,Complex.normSq_conj] at hs ⊢ <;> linarith
end
end NTag.Qutrit.Res
