import NTag.NAngleCompact
namespace NTag.Qutrit.Res.Coh
noncomputable section
open scoped BigOperators ComplexConjugate
def diagMass (a x:I3→ℂ):ℝ:=∑i,Sq (a i)*Sq (x i)
theorem sym_pair (a x:I3→ℂ):
 en a*en x+Sq (ov a x)-2*diagMass a x =
 Sq (a 0*x 1+a 1*x 0)+Sq (a 0*x 2+a 2*x 0)+Sq (a 1*x 2+a 2*x 1) := by
 simp [en,ov,diagMass,Fin.sum_univ_three,Sq,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.star_def]
 ring
theorem symbol_floor (ψ φ:Matrix I3 (Fin 1) ℂ) (hψ:frob ψ=1):
 frob φ/2 ≤ Sq (amplitude diagD ψ φ)+off (xmat ψ φ) := by
 let a:=fun i:I3=>diagPhase i * ψ i 0
 let x:=fun i:I3=>φ i 0
 have ha:en a=frob ψ :=by simp [en,frob,a,map_mul,phase_unit]
 have hx:en x=frob φ :=by simp [en,frob,x]
 have hD:ov a x=amplitude diagD ψ φ :=by simp [ov,amplitude,vec,a,x,diagD,Matrix.diagonal_mul,Fintype.sum_prod_type]
 have hmass:diagMass a x=∑i,Sq (xmat ψ φ i i) := by simp [diagMass,xmat_entry,a,x,map_mul,phase_unit,Complex.star_def]
 have hF:=decomposed (xmat ψ φ);rw [frob_one,hψ,one_mul,←hmass] at hF
 have h:=sym_pair a x;rw [ha,hψ,one_mul,hx,hD] at h
 linarith [Complex.normSq_nonneg (a 0*x 1+a 1*x 0),Complex.normSq_nonneg (a 0*x 2+a 2*x 0),
     Complex.normSq_nonneg (a 1*x 2+a 2*x 1),Complex.normSq_nonneg (amplitude diagD ψ φ)]
theorem one_cap (R v:ℝ)(h:v∈TrueScores 1 1 R):v≤5/6 := by
 obtain ⟨ψ,φ,hψ,hφ,G⟩:=compact_realised (0:Fin 1) R
 have B:=G.2 h
 have H:=cauchy_ov (vec (rot R*ψ)) (vec φ)
 have hU:en (vec (rot R*ψ))=1:=(diag_en _ (rot_unit R) _).trans hψ
 rw [hU,one_mul,en_vec] at H
 change Sq (amplitude (rot R) ψ φ)≤frob φ at H
 rw [singleC,single_eval] at B
 linarith [symbol_floor ψ φ hψ]
end
end NTag.Qutrit.Res.Coh
