import NTag.QutritRawGate
namespace NTag.Qutrit.Res
noncomputable section
open scoped BigOperators ComplexConjugate
def tauScore (t:ℝ) (X:Matrix I3 I3 ℂ) := (2/3+t)*Sq (tr0 X)-t*Sq (pos X)-off X/3
def filt {r s} (t:ℝ) (f:Fin s→Matrix I3 (Fin r) ℂ) (ψ:Matrix I3 (Fin r) ℂ) :=
  (2/3+t)*probs f 1 ψ-t*probs f (Matrix.diagonal diagPhase) ψ-
  (∑ i,∑ j,if i=j then 0 else probs f (unitEntry j i) ψ)/3
def actual {r s} (t:ℝ) (f:Fin s→Matrix I3 (Fin r) ℂ) (ψ:Matrix I3 (Fin r) ℂ) :=
 ((2/3+t)* (measure f (branch 1 ψ)).re + (1/3-t)*(measure f (branch (Matrix.diagonal diagPhase) ψ)).re - (measure f (physicalOutput ψ)).re)
theorem actual_eq {r s} (t:ℝ) (f:Fin s→Matrix I3 (Fin r) ℂ) (ψ:Matrix I3 (Fin r) ℂ) :
 actual t f ψ=filt t f ψ := by simp only [actual,filt,measure_branch,measure_physical,Complex.ofReal_re];ring
theorem single_eq {r} (t:ℝ) (ψ φ:Matrix I3 (Fin r) ℂ) :
 actual t (normFilter φ) ψ=tauScore t (xmat ψ φ) := by
  simp [actual_eq,filt,probs,normFilter,en,tauScore,off,amplitude_identity,amplitude_phase,amplitude_transfer]
def mass (X:Matrix I3 I3 ℂ) : ℝ:=∑ i,‖X i i‖
theorem mass_bounds {r} (ψ φ:Matrix I3 (Fin r) ℂ) (hψ:frob ψ=1) (hφ:frob φ=1):
    mass (xmat ψ φ)≤1 ∧ (r=2→mass (xmat ψ φ)^2 ≤ 2*frob (xmat ψ φ)) := by
  choose u hu he using (fun i:I3=>has_phase (xmat ψ φ i i))
  let ρ:Matrix I3 (Fin r) ℂ:=fun i j=>u i*ψ i j
  have hr:frob ρ=frob ψ:=by simp [ρ,frob,map_mul,hu]
  have HX (i j:I3):xmat ρ φ i j=u i*xmat ψ φ i j:= by
    rw [xmat_entry ρ φ i j,xmat_entry ψ φ i j,Finset.mul_sum];apply Finset.sum_congr rfl;intro k _;dsimp [ρ];ring
  have hF:frob (xmat ρ φ)=frob (xmat ψ φ):=by simp only [frob,HX,map_mul,hu,one_mul]
  have hT:tr0 (xmat ρ φ)=(mass (xmat ψ φ):ℂ):=by simp only [tr0,mass,HX,he,Complex.ofReal_sum]
  have A:=overlap_le ρ φ (hr.trans hψ) hφ
  simp only [hT,Sq,Complex.normSq_ofReal,←sq] at A
  constructor
  · nlinarith [sq_nonneg (mass (xmat ψ φ)-1)]
  · rintro rfl;have T:=two_trace ρ φ
    simpa only [hT,hF,Sq,Complex.normSq_ofReal,pow_two] using T
theorem three_witness (t:ℝ): tauScore t (xmat threeIn threeIn)=2/3+t := by
  rw [three_density];norm_num [tauScore,modelDensity,tr0,pos,off,diagPhase,omega,Sq,Fin.sum_univ_three,Complex.star_def,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
  
theorem two_witness (t:ℝ): tauScore t (xmat twoIn twoIn)=2/3+t-1/18 := by
  rw [two_density]; norm_num [tauScore,modelDensity,tr0,pos,off,diagPhase,omega,Sq,Fin.sum_univ_three,Complex.star_def,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
  
theorem one_uniform (t:ℝ): tauScore t (xmat oneIn oneIn)=4/9+t := by
  rw [one_density]; norm_num [tauScore,modelDensity,tr0,pos,off,diagPhase,omega,Sq,Fin.sum_univ_three,Complex.star_def,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
  ring
end
end NTag.Qutrit.Res
