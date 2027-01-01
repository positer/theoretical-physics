import NTag.QutritGate
namespace NTag.Qutrit
noncomputable section
open scoped BigOperators ComplexConjugate
/-- Transition amplitude of the actual system operation K tensored with I_ref. -/
def amplitude {r} (K:Matrix I3 I3 ℂ) (ψ φ:Matrix I3 (Fin r) ℂ) :=
    ov (vec (K*ψ)) (vec φ)
def unitEntry (j i:I3) : Matrix I3 I3 ℂ := fun x y=> if x=j ∧ y=i then 1 else 0
theorem amplitude_identity {r} (ψ φ:Matrix I3 (Fin r) ℂ) :
    amplitude 1 ψ φ=tr0 (xmat ψ φ) := by simp [amplitude,ov_vec]
theorem amplitude_phase {r} (ψ φ:Matrix I3 (Fin r) ℂ) :
    amplitude (Matrix.diagonal diagPhase) ψ φ=pos (xmat ψ φ) := by
  simp [amplitude,ov,vec,Fintype.sum_prod_type,Matrix.diagonal_mul,pos,xmat_entry,Finset.mul_sum,mul_assoc]
theorem amplitude_transfer {r} (ψ φ:Matrix I3 (Fin r) ℂ) (i j:I3) :
    amplitude (unitEntry j i) ψ φ=xmat ψ φ i j := by
  simp [amplitude,ov,vec,Fintype.sum_prod_type,unitEntry,Matrix.mul_apply,
    ite_mul,ite_and,xmat_entry,Finset.sum_ite_irrel]
def physicalScore {r} (ψ φ:Matrix I3 (Fin r) ℂ) :=
    Sq (amplitude 1 ψ φ) - (Sq (amplitude (Matrix.diagonal diagPhase) ψ φ)
      + ∑ i,∑ j, if i=j then 0 else Sq (amplitude (unitEntry j i) ψ φ))/3
theorem physical_score {r} (ψ φ:Matrix I3 (Fin r) ℂ) :
    physicalScore ψ φ=score (xmat ψ φ) := by simp only [physicalScore,score,off,
      amplitude_identity,amplitude_phase,amplitude_transfer]
end
end NTag.Qutrit
