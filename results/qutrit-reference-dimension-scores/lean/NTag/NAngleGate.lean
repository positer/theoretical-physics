import NTag.NAngleAttain
namespace NTag.Qutrit.Res.Coh
noncomputable section
open scoped BigOperators ComplexConjugate
def outerW:I3→ℝ:=![1/2,0,1/2]
def triW (c:ℝ):I3→ℝ:=![1/(2*(1-c)),-c/(1-c),1/(2*(1-c))]
theorem sym_moment (θ x y:ℝ):moment θ (![x,y,x]:I3→ℝ)=((2*x*Real.cos θ+y:ℝ):ℂ) := by
  have h:cis (-θ)=star (cis θ):=(cis_conj θ).symm
  apply Complex.ext <;> simp [moment,h,Complex.star_def,Complex.mul_re,Complex.mul_im,cis_re,←Complex.ofReal_cos] <;> ring
theorem outer_moment (θ:ℝ)(h:0≤Real.cos θ):
 Sq (moment θ outerW)=(max (Real.cos θ) 0)^2 := by
  rw [outerW,sym_moment,max_eq_left h,Complex.normSq_ofReal];ring
theorem tri_moment (θ:ℝ)(h:Real.cos θ<0):
 Sq (moment θ (triW (Real.cos θ)))=(max (Real.cos θ) 0)^2 := by
  rw [triW,sym_moment,max_eq_right h.le,Complex.normSq_ofReal];field_simp <;> ring
theorem true_full (R:ℝ): IsGreatest (TrueScores 3 1 R) (value (theta R)) := by
  refine ⟨?_,fun v hv=>full_upper R v hv⟩
  by_cases h:0≤Real.cos (theta R)
  · apply flagged_mem R outerW id _ _ (outer_moment _ h) (fun _ _ hn he=>False.elim (hn he)) <;> norm_num [outerW,Fin.forall_fin_succ,Fin.sum_univ_three]
  · have hc:=lt_of_not_ge h
    apply flagged_mem R (triW (Real.cos (theta R))) id _ _ (tri_moment _ hc) (fun _ _ hn he=>False.elim (hn he))
    · have h1 : 0<(1-Real.cos (theta R)):=by linarith
      intro i;fin_cases i
      · exact div_nonneg (by norm_num) (mul_pos (by norm_num) h1).le
      · exact div_nonneg (neg_pos.mpr hc).le h1.le
      · exact div_nonneg (by norm_num) (mul_pos (by norm_num) h1).le
    · rw [Fin.sum_univ_three]
      change 1 / (2 * (1 - Real.cos (theta R))) + -Real.cos (theta R)/(1-Real.cos (theta R))+1 / (2 * (1-Real.cos (theta R)))=1
      field_simp [show 1-Real.cos (theta R)≠0 by linarith];ring
theorem true_two_acute (R:ℝ) (hc:0≤Real.cos (theta R)):IsGreatest (TrueScores 2 1 R) (value (theta R)) := by
  refine ⟨?_,fun v hv=>full_upper R v hv⟩
  apply flagged_mem R outerW (![0,0,1]:I3→Fin 2) _ _ (outer_moment _ hc) <;>
    norm_num [outerW,Fin.forall_fin_succ,Fin.sum_univ_three]
theorem sqrt_four_real : Real.sqrt 4 = 2:=by nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ)≤4), Real.sqrt_nonneg 4]
theorem true_two_pi (R:ℝ) (hc:Real.cos (theta R) = -1):IsGreatest (TrueScores 2 1 R) 1 := by
  have hz: max (Real.cos (theta R)) 0=0:=by rw [hc];norm_num
  have hv:value (theta R)=1:=by rw [value,hz];norm_num [sqrt_four_real]
  refine ⟨?_,fun v hh=>(full_upper R v hh).trans_eq hv⟩
  let w:I3→ℝ:=![1/2,1/2,0]
  have e:cis (theta R)= -1 := by
    have h:=cis_unit (theta R)
    have j: (cis (theta R)).re = -1:= by rw [cis_re,hc]
    have h':(cis (theta R)).im=0:=by rw [Complex.normSq_apply,j] at h;nlinarith [sq_nonneg (cis (theta R)).im]
    apply Complex.ext <;> simp [j,h']
  have H : value (theta R) ∈ TrueScores 2 1 R:=by
    apply flagged_mem R w (![0,1,0]:I3→Fin 2) <;> norm_num [moment,w,e,hz,Fin.forall_fin_succ,Fin.sum_univ_three,Sq]
  simpa only [hv] using H
end
end NTag.Qutrit.Res.Coh
