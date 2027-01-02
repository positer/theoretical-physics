import NTag.NResPoly
import Mathlib.Analysis.Matrix.PosDef
namespace NTag.Qutrit.Res
noncomputable section
open scoped ComplexConjugate Matrix ComplexOrder
theorem normal_herm (t:ℝ) (v:I3→ℂ): (normal t v).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,normal,cc_entry,star_mul',star_add,star_sub,
    apply_ite star,star_zero,star_div₀,star_one,star_ofNat,Complex.star_def,Complex.conj_ofReal]
  simp only [RingHomCompTriple.comp_apply,RingHom.id_apply, show (j=i) = (i=j) by exact propext eq_comm]
  ring
theorem cap_psd {t:ℝ} (ht:0≤t) (v:I3→ℂ) (hs:Sq (v 0)+Sq (v 1)+Sq (v 2)=1) :
    (((spec t:ℂ) • (1:Matrix I3 I3 ℂ))-normal t v).PosSemidef := by
  let M:=((spec t:ℂ) • (1:Matrix I3 I3 ℂ))-normal t v
  have H:M.IsHermitian:=by
    dsimp [M]
    apply Matrix.IsHermitian.sub _ (normal_herm ..)
    ext i j
    by_cases h:i=j <;> simp [Matrix.conjTranspose_apply,h,Ne.symm]
  apply H.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  by_contra! h
  change H.eigenvalues i < 0 at h
  let e:=H.eigenvalues i
  have hm:=H.eigenvalues_mem_spectrum_real i
  rw [spectrum.mem_iff,Algebra.algebraMap_eq_smul_one,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,not_not] at hm
  have E:(e • (1:Matrix I3 I3 ℂ))-M = -((((spec t-e:ℝ):ℂ) • (1:Matrix I3 I3 ℂ))-normal t v):=by
    ext i j : 1
    simp only [M,Matrix.sub_apply,Matrix.smul_apply,Matrix.neg_apply,Complex.ofReal_sub,Complex.real_smul,smul_eq_mul]
    ring
  rw [show H.eigenvalues i=e from rfl,E,Matrix.det_neg,det_normal _ _ _ hs] at hm
  have hp:=det_pos ht (show spec t<spec t-e by dsimp [e];linarith) (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) hs
  simp at hm
  exact (ne_of_gt hp) hm
end
end NTag.Qutrit.Res
