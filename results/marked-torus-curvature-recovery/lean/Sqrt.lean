import CutModel
open Matrix
open scoped Matrix.Norms.L2Operator
namespace TorusExact
noncomputable section
set_option maxHeartbeats 1000000
theorem diag_l2_bound (A : Mat) (i : Fin 2) : |A i i| ≤ ‖A‖ := by
  let E : Mat := diagonal (Pi.single i (1:ℝ))
  have he : ‖E‖=1 := by simp [E,Pi.norm_single]
  have ee : E*A*E = (A i i) • E := by
    ext j k
    by_cases hj : j=i <;> by_cases hk : k=i <;>
      simp [E,diagonal_mul,mul_diagonal,Matrix.diagonal_apply,hj,hk,eq_comm]
    intro e; exact (hk e.symm).elim
  calc |A i i| = ‖(A i i) • E‖ := by rw [norm_smul,he,mul_one,Real.norm_eq_abs]
       _ = ‖E*A*E‖ := by rw [ee]
       _ ≤ ‖E*A‖*‖E‖ := norm_mul_le _ _
       _ ≤ (‖E‖*‖A‖)*‖E‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
       _ = ‖A‖ := by rw [he,one_mul,mul_one]
theorem unitary_conj_norm (U : unitary Mat) (A : Mat) : ‖Unitary.conjStarAlgAut ℝ Mat U A‖=‖A‖ := by
  change ‖(U:Mat)*A*(↑(star U):Mat)‖=‖A‖
  rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]
theorem unitary_conj_psd (U : unitary Mat) (A : Mat) (h : A.PosSemidef) :
    (Unitary.conjStarAlgAut ℝ Mat U A).PosSemidef := by
  change ((U:Mat)*A*(U:Mat)ᴴ).PosSemidef
  exact h.mul_mul_conjTranspose_same (U:Mat)
theorem psd_spectral_bounds (G H : Mat) (hg : G.PosSemidef) (hh : H.PosSemidef)
    (μ : ℝ) (hlg : (G-μ • (1:Mat)).PosSemidef) (hlh : (H-μ • (1:Mat)).PosSemidef) :
    ‖G-H‖ ≤ √‖G*G-H*H‖ ∧ 2*μ*‖G-H‖ ≤ ‖G*G-H*H‖ := by
  let S := G-H
  let W := G*G-H*H
  have hS : S.IsHermitian := hg.isHermitian.sub hh.isHermitian
  let U := star hS.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ Mat U
  let d := hS.eigenvalues
  have he : φ S = diagonal d := hS.conjStarAlgAut_star_eigenvectorUnitary
  have hopen : ‖S‖=‖d‖ := by rw [← unitary_conj_norm U S,show Unitary.conjStarAlgAut ℝ Mat U S = diagonal d from he,Matrix.l2_opNorm_diagonal]
  have pG := unitary_conj_psd U G hg
  have pH := unitary_conj_psd U H hh
  have flo (A : Mat) (hA : (A-μ • (1:Mat)).PosSemidef) (i : Fin 2) : μ ≤ φ A i i := by
    have h := unitary_conj_psd U (A-μ • (1:Mat)) hA
    change (φ (A-μ • (1:Mat))).PosSemidef at h
    rw [map_sub,map_smul,map_one] at h
    have h' := h.diag_nonneg (i:=i)
    simpa using h'
  have ke : φ G - φ H = diagonal d := by rw [←map_sub]; exact he
  have we : φ W = (φ G)*diagonal d+diagonal d*(φ H) := by
    change φ (G*G-H*H) = _
    rw [map_sub,map_mul,map_mul,←ke]
    noncomm_ring
  have both (i : Fin 2) : (d i)^2 ≤ ‖W‖ ∧ 2*μ*|d i| ≤ ‖W‖ := by
    have hdiff := congrArg (fun A : Mat => A i i) ke
    simp only [Matrix.sub_apply,Matrix.diagonal_apply_eq] at hdiff
    have diag := congrArg (fun A : Mat => A i i) we
    simp only [Matrix.add_apply,mul_diagonal,diagonal_mul] at diag
    change φ W i i= φ G i i*d i + d i * φ H i i at diag
    have absw : |φ W i i| = |d i| *(φ G i i+φ H i i) := by
      rw [diag,show φ G i i*d i + d i*φ H i i = d i*(φ G i i+φ H i i) by ring,abs_mul]
      rw [abs_of_nonneg (add_nonneg (pG.diag_nonneg (i:=i)) (pH.diag_nonneg (i:=i)))]
    have bound := diag_l2_bound (φ W) i
    rw [absw,unitary_conj_norm U W] at bound
    have da : |d i| ≤ φ G i i+φ H i i := by
      rw [← hdiff]
      exact abs_le.mpr ⟨by linarith [pG.diag_nonneg (i:=i)],by linarith [pH.diag_nonneg (i:=i)]⟩
    constructor
    · calc _ = |d i| * |d i| := by rw [← abs_mul, ←sq, abs_of_nonneg (sq_nonneg _)]
           _ ≤ _ := (mul_le_mul_of_nonneg_left da (abs_nonneg _)).trans bound
    · calc _ ≤ |d i| *(φ G i i+φ H i i) := by
             rw [mul_comm (2*μ)]
             exact mul_le_mul_of_nonneg_left (by linarith [flo G hlg i,flo H hlh i]) (abs_nonneg _)
           _ ≤ _ := bound
  change ‖S‖ ≤ √‖W‖ ∧ 2*μ*‖S‖ ≤ ‖W‖
  rw [hopen]
  constructor
  · apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact (Real.le_sqrt (abs_nonneg _) (norm_nonneg _)).mpr (by simpa using (both i).1)
  · by_cases hm : 0<2*μ
    · rw [mul_comm (2*μ)]
      apply (le_div_iff₀ hm).mp
      apply (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hm.le)).mpr
      intro i
      rw [Real.norm_eq_abs,le_div_iff₀ hm,mul_comm]
      exact (both i).2
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hm) (norm_nonneg _)).trans (norm_nonneg _)
end
#print axioms diag_l2_bound
#print axioms unitary_conj_norm
#print axioms unitary_conj_psd
#print axioms psd_spectral_bounds
end TorusExact
