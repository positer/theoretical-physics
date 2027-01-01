import NTag.QutritPhysical
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
namespace NTag.Qutrit
noncomputable section
open scoped BigOperators ComplexConjugate
theorem ker_unit (ψ φ:Matrix I3 (Fin 2) ℂ) :
    ∃ k:I3→ℂ,en k=1 ∧ (xmat ψ φ).mulVec k=0 := by
  let X := xmat ψ φ
  have hd : X.det=0 := by simp only [X,Matrix.det_fin_three,xmat_entry,Fin.sum_univ_two]; ring
  obtain ⟨k,hk,hk0⟩ := X.exists_mulVec_eq_zero_iff.mpr hd
  have hpos : 0<en k := by
    by_contra! h
    apply hk
    funext i
    have hle := Finset.single_le_sum (fun (j:I3) (_ : j ∈ Finset.univ) => Complex.normSq_nonneg (k j)) (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp (le_antisymm (hle.trans h) (Complex.normSq_nonneg _))
  let a := ((Real.sqrt (en k))⁻¹:ℝ)
  have ha : a^2 * en k=1 := by
    dsimp [a]; rw [inv_pow,Real.sq_sqrt hpos.le,inv_mul_cancel₀ hpos.ne']
  refine ⟨(a:ℂ) • k,?_,?_⟩
  · simpa [en,Pi.smul_apply,smul_eq_mul,Sq,Complex.normSq_ofReal,pow_two,←Finset.mul_sum] using ha
  · rw [Matrix.mulVec_smul,hk0,smul_zero]
def perp (k:I3→ℂ) : Matrix I3 I3 ℂ := fun i j=>(if i=j then 1 else 0) - k i * star (k j)
theorem perp_frob (k:I3→ℂ) (hk:en k=1) : frob (perp k)=2 := by
  have d (i j:I3) : Sq (perp k i j) = (if i=j then 1-2*Sq (k i) else 0)+Sq (k i)*Sq (k j) := by
    by_cases h:i=j
    · subst j
      simp [Sq,perp,Complex.normSq_sub,Complex.star_def,Complex.mul_conj]
      <;> ring
    · simp [Sq,perp,h,Complex.star_def]
  simp only [frob,d,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    ←Finset.mul_sum,Finset.sum_sub_distrib]
  norm_num [en] at hk ⊢
  <;> simp [hk,Finset.sum_mul] <;> norm_num
theorem perp_overlap (X:Matrix I3 I3 ℂ) (k:I3→ℂ) (hk:X.mulVec k=0) :
    ov (vec X) (vec (perp k))=tr0 X := by
  have hr (i:I3):∑ j,X i j*k j =0 := congrFun hk i
  have hz (i:I3) : (∑ j,X i j*(star (k i)* k j))=0 := by
    calc _ = star (k i) * ∑ j,X i j*k j := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
         _ = 0 := by rw [hr,mul_zero]
  classical
  simp [ov,vec,Fintype.sum_prod_type,perp,star_sub,star_mul',Finset.sum_sub_distrib,
    mul_sub,mul_ite,tr0, eq_comm,mul_comm (k _)]
  simp only [Complex.star_def] at hz
  simp [hz]
theorem two_trace (ψ φ:Matrix I3 (Fin 2) ℂ) :
    Sq (tr0 (xmat ψ φ)) ≤ 2*frob (xmat ψ φ) := by
  obtain ⟨k,hk,hK⟩:=ker_unit ψ φ
  have h:=weighted_cauchy (fun _ : I3 × I3=>1) (vec (xmat ψ φ)) (vec (perp k)) (by simp [Sq])
  have hh : mix (fun _ : I3 × I3=>1) (vec (xmat ψ φ)) (vec (perp k))=ov (vec (xmat ψ φ)) (vec (perp k)) := by simp [mix,ov]
  simpa [hh,perp_overlap _ _ hK,en_vec,perp_frob _ hk,mul_comm] using h
theorem two_upper (ψ φ:Matrix I3 (Fin 2) ℂ) (hψ:frob ψ=1) (hφ:frob φ=1)
    (t:ℝ) (ht:tr0 (xmat ψ φ)=(t:ℂ)) :
    score (xmat ψ φ)≤17/18 := score_upper2 _ (overlap_le _ _ hψ hφ) (two_trace _ _)
      (actual_defect _ _ hψ hφ t ht)
end
end NTag.Qutrit
