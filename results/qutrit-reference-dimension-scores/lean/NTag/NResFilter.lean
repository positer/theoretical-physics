import NTag.NResPhysical
namespace NTag.Qutrit.Res
noncomputable section
open scoped BigOperators ComplexConjugate
private theorem rap {r s} (f:Fin s→Matrix I3 (Fin r) ℂ) (ψ:Matrix I3 (Fin r) ℂ)
    (K:Matrix I3 I3 ℂ) (c:Fin s→ℂ) :
    amplitude K ψ (pull f c) = ov (fun k=>amplitude K ψ (f k)) c := by
  simp only [amplitude,ov,vec,pull,Complex.star_def,map_sum,map_mul,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring
private theorem rpi {r s} (f:Fin s→Matrix I3 (Fin r) ℂ) (ψ:Matrix I3 (Fin r) ℂ)
    (c:Fin s→ℂ) (K:Matrix I3 I3 ℂ) :
    Sq (amplitude K ψ (pull f c)) ≤ en c * probs f K ψ := by
  rw [rap,mul_comm]; exact cauchy_ov _ _
theorem compression {r s} {t:ℝ} (ht:0≤t) (f:Fin s→Matrix I3 (Fin r) ℂ) (ψ:Matrix I3 (Fin r) ℂ)
   (c:Fin s→ℂ) (hc:c=fun k=>amplitude 1 ψ (f k)) :
   en c * filt t f ψ ≤ tauScore t (xmat ψ (pull f c)) := by
  have h0:Sq (amplitude 1 ψ (pull f c))=(en c)^2 := by
    rw [rap,←hc,self_ov]; simp [Sq, Complex.normSq_ofReal,pow_two]
  have hd:=rpi f ψ c (Matrix.diagonal diagPhase)
  have ho : (∑ i,∑ j,if i=j then 0 else Sq (amplitude (unitEntry j i) ψ (pull f c))) ≤
      en c*(∑ i,∑ j,if i=j then 0 else probs f (unitEntry j i) ψ) := by
    simp only [Finset.mul_sum,mul_ite,mul_zero]
    exact Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>by split <;> first | exact le_rfl | exact rpi _ _ _ _))
  have he:probs f 1 ψ=en c := by rw [hc]; rfl
  simp only [amplitude_transfer] at ho
  simp only [amplitude_identity] at h0
  simp only [amplitude_phase] at hd
  unfold filt tauScore off; rw [he,h0]; nlinarith [mul_le_mul_of_nonneg_left hd ht]
theorem filter_lift {r s} {t L:ℝ} (ht:0≤t) (hL:0≤L) (ψ:Matrix I3 (Fin r) ℂ)
    (f:Fin s→Matrix I3 (Fin r) ℂ) (hf:IsFilter f)
    (h:∀ φ,tauScore t (xmat ψ φ)≤ L*frob φ) : actual t f ψ≤L := by
  let c:=fun k=>amplitude 1 ψ (f k)
  have hc:=compression ht f ψ c rfl
  have hd:tauScore t (xmat ψ (pull f c))≤L*(en c):=(h _).trans (mul_le_mul_of_nonneg_left (hf c) hL)
  rw [actual_eq]
  by_cases hpos : 0 < en c
  · exact le_of_mul_le_mul_left ((hc.trans hd).trans_eq (mul_comm L _)) hpos
  · have h00:probs f 1 ψ≤0 := le_of_not_gt hpos
    have hh (K:Matrix I3 I3 ℂ):0 ≤ probs f K ψ := by unfold probs en; exact Finset.sum_nonneg fun _ _=>Complex.normSq_nonneg _
    have h0:0≤∑ i,∑ j,if i=j then 0 else probs f (unitEntry j i) ψ :=
      Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>by split <;> first | exact le_rfl | apply hh
    unfold filt
    nlinarith [mul_nonneg ht (hh (Matrix.diagonal diagPhase)), mul_nonpos_of_nonneg_of_nonpos ht h00]
end
end NTag.Qutrit.Res
