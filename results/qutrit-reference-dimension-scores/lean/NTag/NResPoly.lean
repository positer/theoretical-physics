import NTag.NResAlg
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
namespace NTag.Qutrit.Res
noncomputable section
open scoped ComplexConjugate
def a (t:ℝ):ℂ:=((2/3+t:ℝ):ℂ)-(t:ℂ)*omega
def cc (t:ℝ):Matrix I3 I3 ℂ:= ![![1,star (a t),a t],![a t,1,star (a t)],![star (a t),a t,1]]
def normal (t:ℝ) (v:I3→ℂ):Matrix I3 I3 ℂ:= fun i j=>v i*star (v j)*cc t i j
theorem cc_entry (t:ℝ) (i j:I3): cc t i j=
  ((2/3+t:ℝ):ℂ)-(t:ℂ)*diagPhase i*star (diagPhase j)+(if i=j then 1/3 else 0) := by
  have h:=Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  fin_cases i <;> fin_cases j <;>
    norm_num [cc,a,diagPhase,omega,Complex.star_def,Complex.ext_iff,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im]
  all_goals constructor
  all_goals nlinarith [congrArg (fun x:ℝ=>t*x) h]
theorem norm_a (t:ℝ): Sq (a t)=sqc t := by
  have h:=Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  simp [a,sqc,Sq,omega,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring_nf; rw [h];ring
theorem dc_a (t:ℝ):1+(a t)^3+(star (a t))^3-3*(a t)*star (a t)=(dc t:ℂ) := by
  have h:=Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  apply Complex.ext
  all_goals simp [a,dc,omega,pow_succ,Complex.mul_re,Complex.mul_im]
  all_goals ring_nf
  rw [h]; ring
theorem det_normal (t l:ℝ) (v:I3→ℂ) (hs:Sq (v 0)+Sq (v 1)+Sq (v 2)=1):
    (((l:ℂ) • (1:Matrix I3 I3 ℂ))-normal t v).det =
    (cub t l (Sq (v 0)) (Sq (v 1)) (Sq (v 2)):ℂ) := by
  let P := fun i:I3=>(Sq (v i):ℂ)
  have hp (i:I3) : P i=v i*star (v i):=by simp [P,Sq,Complex.mul_conj]
  have H : P 0+P 1+P 2=1 := by dsimp [P];exact_mod_cast hs
  have ha:((sqc t:ℝ):ℂ)=a t*star (a t):=by rw [←norm_a]; simp [Sq,Complex.mul_conj]
  simp only [Matrix.det_fin_three, Matrix.sub_apply, normal, Matrix.smul_apply,smul_eq_mul]
  norm_num [cc,Matrix.one_apply] 
  push_cast [cub,e2]
  change _= (l:ℂ)^3-(l:ℂ)^2+_*(P 0*P 1+P 0*P 2+P 1*P 2)-(dc t:ℂ)*P 0*P 1*P 2
  rw [←dc_a,ha]
  have hE:=congrArg (fun x:ℂ=>(l:ℂ)^2*x) H
  simp only [hp,Complex.star_def] at hE ⊢
  linear_combination -hE
end
end NTag.Qutrit.Res
