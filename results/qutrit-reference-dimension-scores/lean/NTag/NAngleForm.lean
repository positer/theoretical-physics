import NTag.NAngleCapEq
namespace NTag.Qutrit.Res.Coh
noncomputable section
open scoped BigOperators ComplexConjugate
def arms (t:ℝ):I3→ℂ:=![cis t,1,cis (-t)]
theorem arms_unit (t:ℝ)(i:I3): Sq (arms t i)=1:=by fin_cases i <;> first |apply cis_unit | exact map_one _
def atom {r} (ψ φ:Matrix I3 (Fin r) ℂ) (i:I3):ℂ:= diagPhase i*xmat ψ φ i i
def quadratic (t:ℝ)(d:I3→ℂ):ℝ:=
 Sq (∑i,arms t i*d i)-Sq (∑i,d i)/3+(∑i,Sq (d i))/3
theorem diag_amp {r} (w:I3→ℂ) (ψ φ:Matrix I3 (Fin r) ℂ):
 amplitude (Matrix.diagonal w) ψ φ=∑i,w i*xmat ψ φ i i :=by
 simp [amplitude,ov,vec,Fintype.sum_prod_type,Matrix.diagonal_mul,xmat_entry,Finset.mul_sum,mul_assoc]
theorem phase_norm (i:I3):diagPhase i*star (diagPhase i)=1:=by
 rw [Complex.star_def,Complex.mul_conj,phase_unit];norm_num
theorem amp_rot_atom {r}(R:ℝ)(ψ φ:Matrix I3 (Fin r) ℂ):
 omega*amplitude (rot R) ψ φ=∑i,arms (theta R) i*atom ψ φ i :=by
 rw [rot,diag_amp,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
 rw [arms,←phase_formula,atom]
 linear_combination -(omega*rotPhase R i*xmat ψ φ i i)*(phase_norm i)
theorem one_form (R:ℝ)(ψ φ:Matrix I3 (Fin 1) ℂ):
 singleC R ψ φ = quadratic (theta R) (atom ψ φ)-frob ψ*frob φ/3 :=by
 have ht:=congrArg Sq (amp_rot_atom R ψ φ);rw [map_mul,show Sq omega=1 from phase_unit 1,one_mul] at ht
 have hd:amplitude diagD ψ φ=∑i,atom ψ φ i:=diag_amp _ _ _
 have hO:=decomposed (xmat ψ φ);rw [frob_one] at hO
 have hZ:∑i,Sq (atom ψ φ i)=∑i,Sq (xmat ψ φ i i):=by simp [atom,map_mul,phase_unit]
 rw [singleC,single_eval,ht,hd,quadratic,hZ];linarith
def kern (t:ℝ)(i j:I3):ℂ:=arms t i*star (arms t j)-1/3+(if i=j then 1/3 else 0)
theorem field_kernel (t:ℝ)(z:I3→ℂ):(quadratic t z:ℂ)=∑i,∑j,z i*star (z j)*kern t i j :=by
 simp only [quadratic,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_sum,Sq,←Complex.mul_conj,Complex.star_def,kern,Fin.sum_univ_three,Fin.isValue,Fin.reduceEq,ite_false,ite_true]
 norm_num [map_add,map_mul];ring
def adj (t:ℝ):ℂ:=cis t-1/3
def out (t:ℝ):ℂ:=cis t*cis t-1/3
theorem ker_entries (t:ℝ):
 (fun i j=>kern t i j)=(![![1,adj t,out t],![star (adj t),1,adj t],![star (out t),star (adj t),1]]:Matrix I3 I3 ℂ) :=by
 have H:cis t*star (cis t)=1:=by rw [Complex.star_def,Complex.mul_conj,cis_unit];norm_num
 funext i j;fin_cases i <;>fin_cases j <;> simp [kern,arms,←cis_conj,H,adj,out,star_mul',star_sub,star_div₀,mul_comm] <;> first |rw [←H];ring|ring
 all_goals rfl
def A (t:ℝ):ℝ:=‖adj t‖
def Bv (t:ℝ):ℝ:=‖out t‖
theorem form_box (t:ℝ) (d:I3→ℂ):
 quadratic t d≤(‖d 0‖)^2+(‖d 1‖)^2+(‖d 2‖)^2+
  2*A t*‖d 1‖*(‖d 0‖+‖d 2‖)+2*Bv t*‖d 0‖*‖d 2‖ :=by
 have H:=congrArg Complex.re (field_kernel t d)
 simp only [Complex.ofReal_re,Complex.re_sum] at H;rw [H]
 calc _ ≤ ∑i,∑j,‖d i‖*‖d j‖*‖kern t i j‖:=
       Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>by simpa [norm_mul,Complex.star_def] using Complex.re_le_norm (d i*star (d j)*kern t i j)
      _ = _ := by simp [Fin.sum_univ_three,show kern t= _ from ker_entries t,A,Bv,Complex.star_def];ring
theorem adj_sq (t:ℝ):(A t)^2=(10-6*Real.cos t)/9 :=by
 rw [A,←Complex.normSq_eq_norm_sq,adj,Complex.normSq_sub,cis_unit];simp [Complex.mul_re,cis_re,Complex.normSq_ofReal];ring
theorem out_sq (t:ℝ):(Bv t)^2=(16-12*(Real.cos t)^2)/9 :=by
 rw [Bv,←Complex.normSq_eq_norm_sq,out,cis_mul,Complex.normSq_sub,cis_unit];simp [Complex.mul_re,cis_re,Complex.normSq_ofReal,←two_mul,Real.cos_two_mul];ring
end
end NTag.Qutrit.Res.Coh
