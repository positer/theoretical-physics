import NTag.NResPhysical
namespace NTag.Qutrit.Res
noncomputable section
open scoped BigOperators ComplexConjugate
def pair {r:ℕ} (j k:Fin r) (u:ℂ) : Matrix I3 (Fin r) ℂ :=
  fun i b=> if i=0 ∧ b=j then ((Real.sqrt 2/2:ℝ):ℂ) else if i=1 ∧ b=k then u*((Real.sqrt 2/2:ℝ):ℂ) else 0
theorem pair_x {r:ℕ} (j k:Fin r) (u:ℂ) :
 xmat (pair j k 1) (pair j k u)=
 ![![1/2,if j=k then star u / 2 else 0,0],![if j=k then 1/2 else 0,star u/2,0],![0,0,0]] := by
  have h:(↑(Real.sqrt 2):ℂ)^2=2:=by exact_mod_cast Real.sq_sqrt (by norm_num:(0:ℝ)≤2)
  ext i l : 1
  fin_cases i <;> fin_cases l <;> by_cases hj:j=k
  all_goals norm_num [pair,xmat_entry,ite_mul,mul_ite,star_mul',Complex.star_def,hj,Ne.symm]
  all_goals ring_nf
  all_goals rw [h]; norm_num [map_ofNat] 
  all_goals ring
theorem pair_norm {r:ℕ} (j k:Fin r) (u:ℂ) (hu:Sq u=1) : frob (pair j k u)=1 := by
  
  simp [pair,frob,Fin.sum_univ_three,apply_ite Sq,map_mul,hu,Sq,Complex.normSq_ofReal,←sq];norm_num
def basis (r:ℕ) (a:Fin r): Matrix I3 (Fin r) ℂ:=fun i j=>if i=0 ∧ j=a then 1 else 0
theorem basis_norm (r:ℕ) (a:Fin r) : frob (basis r a)=1 := by simp [frob,basis,Fin.sum_univ_three,apply_ite Sq,Sq,Finset.filter_eq']
theorem basis_value (r:ℕ) (a:Fin r) (t:ℝ):tauScore t (xmat (basis r a) (basis r a))=2/3 := by
  simp [tauScore,tr0,pos,off,xmat_entry,basis,Fin.sum_univ_three,mul_ite,apply_ite star,diagPhase,omega,Sq]
  
end
end NTag.Qutrit.Res
