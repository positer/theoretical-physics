import FW.Uniform
set_option autoImplicit false
noncomputable section
open Complex
namespace FW
theorem mprob_trace {S O:Type*} [Fintype S] [Fintype O] (E:Effect S O) (x:S→ℂ) (f:S→ℕ) (w:ℕ) :
    mprob E x f w=(∑ i:Fin 5,outcome E (path x f w i))/5 := by
  have h1 : path x f w 1=path x f w 0 := rfl
  have h2 : path x f w 2=path x f w 0 := rfl
  have h4 : path x f w 4=path x f w 3 := rfl
  simp [mprob,average,sector,Fin.sum_univ_succ]; rw [h1,h2,h4]; ring
theorem u_one_re : (u 1).re= -1/2 := by
  change ((ζ^10)^1).re= -1/2
  rw [pow_one,phase_re]; norm_num only [Nat.cast_ofNat]
  rw [show 2*Real.pi*10/15=Real.pi/3+Real.pi by ring, Real.cos_add_pi,Real.cos_pi_div_three]
theorem trace_one : ‖3*u 1 + 2‖=Real.sqrt 7 := by
  have hu : ‖u 1‖=1 := W_unit _ _ _
  have h1 := Complex.sq_norm (u 1); rw [hu] at h1
  have hs := Complex.sq_norm (3*u 1+2)
  simp [Complex.normSq_apply,mul_re,mul_im] at h1 hs
  have hz:=u_one_re
  have H : ‖3*u 1+2‖^2=7 := by nlinarith
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤7),Real.sqrt_nonneg 7,norm_nonneg (3*u 1+2)]
theorem trace_three : ‖3*u 3 + 2‖=5 := by
  have h3 : u 3=1 := by change (ζ^10)^3=1; rw [←pow_mul,root_reduce]; norm_num
  rw [h3]; norm_num
theorem uniform_one : ‖delta 1‖/2=Real.sqrt 7/5*Real.sin (2*Real.pi/5) := by
  rw [trace_formula,trace_one]; norm_num
  exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).le
theorem uniform_three : ‖delta 3‖/2=Real.sin (Real.pi/5) := by
  rw [trace_formula,trace_three]; norm_num
  rw [show 2*Real.pi*3/5=Real.pi/5+Real.pi by ring,Real.sin_add_pi,abs_neg,abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))]
theorem k1_nonperfect : |Real.sin (2*Real.pi/5)|<1 := by
  have hpos := Real.sin_pos_of_pos_of_lt_pi (x:=2*Real.pi/5) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [abs_of_pos hpos]
  have hcos : 0<Real.cos (2*Real.pi/5) := by apply Real.cos_pos_of_mem_Ioo; constructor <;> linarith [Real.pi_pos]
  nlinarith [Real.sin_sq_add_cos_sq (2*Real.pi/5),mul_pos hcos hcos,Real.sin_le_one (2*Real.pi/5)]
end FW
