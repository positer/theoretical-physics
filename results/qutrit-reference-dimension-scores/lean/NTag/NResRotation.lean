import NTag.NResPhysical
namespace NTag.Qutrit.Res
noncomputable section
open scoped BigOperators ComplexConjugate
def rotPhase (R:ℝ):I3→ℂ := ![Complex.exp ((-R:ℝ)*Complex.I),1,Complex.exp ((R:ℂ)*Complex.I)]
theorem exp_at_res : Complex.exp (((2*Real.pi/3:ℝ):ℂ)*Complex.I)=omega := by
  rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  rw [show (2*Real.pi/3:ℝ)=Real.pi-Real.pi/3 by ring]
  rw [Real.cos_pi_sub,Real.sin_pi_sub,Real.cos_pi_div_three,Real.sin_pi_div_three]
  apply Complex.ext <;> norm_num [omega,Complex.mul_re,Complex.mul_im]
theorem rotation_matrix : Matrix.diagonal (rotPhase (2*Real.pi/3))=star omega • Matrix.diagonal diagPhase := by
  have hh:Complex.exp ((-(2*Real.pi/3):ℝ)*Complex.I)=star omega := by
    rw [←exp_at_res,Complex.star_def,←Complex.exp_conj]
    simp;congr 1
  have hu:=phase_unit 1
  change Sq omega=1 at hu
  have hs:star omega*omega=1 :=by rw [mul_comm,Complex.star_def,Complex.mul_conj,hu];norm_num
  have h2:star omega*star omega=omega :=by
    apply Complex.ext <;> norm_num [omega,Complex.star_def,Complex.mul_re,Complex.mul_im] <;> nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ)≤3)]
  ext i j : 1
  by_cases h:i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul]
    fin_cases i <;> simp [rotPhase,diagPhase,hs,h2] at *
    all_goals first | exact hh | simpa using exp_at_res
  · simp [h]
end
end NTag.Qutrit.Res
