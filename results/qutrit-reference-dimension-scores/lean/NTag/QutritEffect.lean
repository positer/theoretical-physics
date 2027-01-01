import NTag.QutritPhase
namespace NTag.Qutrit
noncomputable section
open scoped BigOperators ComplexConjugate
def pull {r s} (f:Fin s→Matrix I3 (Fin r) ℂ) (c:Fin s→ℂ) : Matrix I3 (Fin r) ℂ :=
    fun i j=>∑ k,c k*f k i j
/-- A finite detector amplitude map. This is contractivity of its adjoint. -/
def IsFilter {r s} (f:Fin s→Matrix I3 (Fin r) ℂ) := ∀ c,frob (pull f c)≤en c
def probs {r s} (f:Fin s→Matrix I3 (Fin r) ℂ) (K:Matrix I3 I3 ℂ) (ψ:Matrix I3 (Fin r) ℂ) :=
    en (fun k=>amplitude K ψ (f k))
def filterScore {r s} (f:Fin s→Matrix I3 (Fin r) ℂ) (ψ:Matrix I3 (Fin r) ℂ) :=
    probs f 1 ψ - (probs f (Matrix.diagonal diagPhase) ψ +
      ∑ i, ∑ j, if i=j then 0 else probs f (unitEntry j i) ψ)/3
private theorem amp_pull {r s} (f:Fin s→Matrix I3 (Fin r) ℂ) (ψ:Matrix I3 (Fin r) ℂ)
    (K:Matrix I3 I3 ℂ) (c:Fin s→ℂ) :
    amplitude K ψ (pull f c) = ov (fun k=>amplitude K ψ (f k)) c := by
  simp only [amplitude,ov,vec,pull,Complex.star_def,map_sum,map_mul,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring
theorem cauchy_ov {K} [Fintype K] (x y : K→ℂ) : Sq (ov x y)≤en x*en y := by
  have h:= weighted_cauchy (fun _ : K=>1) x y (by simp [Sq])
  simpa [ov,mix] using h
theorem self_ov {K} [Fintype K] (x:K→ℂ) : ov x x=(en x:ℂ) := by
  simp [ov,en,Sq,Complex.star_def,Complex.mul_conj]
private theorem pull_ineq {r s} (f:Fin s→Matrix I3 (Fin r) ℂ) (ψ:Matrix I3 (Fin r) ℂ)
    (c:Fin s→ℂ) (K:Matrix I3 I3 ℂ) :
    Sq (amplitude K ψ (pull f c)) ≤ en c * probs f K ψ := by
  rw [amp_pull,mul_comm]; exact cauchy_ov _ _
theorem filter_compress {r s} (f:Fin s→Matrix I3 (Fin r) ℂ) (ψ:Matrix I3 (Fin r) ℂ)
    (c:Fin s→ℂ) (hc:c=fun k=>amplitude 1 ψ (f k)) :
    en c * filterScore f ψ ≤ physicalScore ψ (pull f c) := by
  have h0:Sq (amplitude 1 ψ (pull f c))=(en c)^2 := by
    rw [amp_pull,←hc,self_ov]; simp [Sq, Complex.normSq_ofReal,pow_two]
  have hd:=pull_ineq f ψ c (Matrix.diagonal diagPhase)
  have ho : (∑ i,∑ j,if i=j then 0 else Sq (amplitude (unitEntry j i) ψ (pull f c))) ≤
      en c*(∑ i,∑ j,if i=j then 0 else probs f (unitEntry j i) ψ) := by
    simp only [Finset.mul_sum,mul_ite,mul_zero]
    exact Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>by split <;> first | exact le_rfl | exact pull_ineq _ _ _ _))
  have he:probs f 1 ψ=en c := by rw [hc]; rfl
  simp only [filterScore,physicalScore,h0,he]; nlinarith
theorem amp_scaled {r} (K:Matrix I3 I3 ℂ) (ψ φ:Matrix I3 (Fin r) ℂ) (z:ℂ) :
    amplitude K ψ (z • φ)=star z * amplitude K ψ φ := by
  simp only [amplitude,ov,vec,Matrix.smul_apply,smul_eq_mul,star_mul',Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _; ring
theorem phys_scaled {r} (ψ φ:Matrix I3 (Fin r) ℂ) (z:ℂ) :
    physicalScore ψ (z • φ)=Sq z * physicalScore ψ φ := by
  simp [physicalScore,amp_scaled,Sq,div_eq_mul_inv,mul_sub,mul_add,mul_ite,Finset.mul_sum,←mul_assoc,Complex.star_def]
theorem subnorm_bound {r} (V:ℝ) (hV:0≤V) (hM:IsGreatest (ActualScores r) V)
    (ψ φ:Matrix I3 (Fin r) ℂ) (hψ:frob ψ=1) : physicalScore ψ φ ≤ V * frob φ := by
  have hn : 0 ≤ frob φ := Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>Complex.normSq_nonneg _
  by_cases hz : frob φ=0
  · have he : en (vec φ)=0 := (en_vec φ).trans hz
    have hφ : φ=0 := by
      ext i j : 1
      exact Complex.normSq_eq_zero.mp (le_antisymm ((Finset.single_le_sum
        (fun (k:I3 × Fin r) (_ : k∈Finset.univ)=>Complex.normSq_nonneg (vec φ k))
        (Finset.mem_univ (i,j))).trans he.le) (Complex.normSq_nonneg _))
    rw [hφ]
    simp [physicalScore,amplitude,vec,ov,frob,Sq]
  · let z:ℂ := ((Real.sqrt (frob φ))⁻¹ : ℝ)
    have hmul : Sq z * frob φ=1 := by
      simp only [z,Sq,Complex.normSq_ofReal,←sq,inv_pow,Real.sq_sqrt hn,inv_mul_cancel₀ hz]
    have hv:=hM.2 (show physicalScore ψ (z • φ) ∈ ActualScores r from
      ⟨ψ,z • φ,hψ,(scale_frob z φ).trans hmul,rfl⟩)
    rw [phys_scaled] at hv
    calc
      _ = (Sq z * physicalScore ψ φ)*frob φ := by linear_combination -(physicalScore ψ φ)*hmul
      _ ≤ V*frob φ := mul_le_mul_of_nonneg_right hv hn
theorem filter_bound {r s} (V:ℝ) (hV:0≤V) (hM:IsGreatest (ActualScores r) V)
    (f:Fin s→Matrix I3 (Fin r) ℂ) (hf:IsFilter f) (ψ:Matrix I3 (Fin r) ℂ) (hψ:frob ψ=1) :
    filterScore f ψ ≤ V := by
  let c:=fun k=>amplitude 1 ψ (f k)
  have hc:=filter_compress f ψ c rfl
  have h:= (subnorm_bound V hV hM ψ (pull f c) hψ).trans (mul_le_mul_of_nonneg_left (hf c) hV)
  by_cases hpos : 0 < en c
  · exact (le_of_mul_le_mul_left ((hc.trans h).trans_eq (mul_comm V _)) hpos)
  · have h00:probs f 1 ψ≤0 := le_of_not_gt hpos
    have hh (K:Matrix I3 I3 ℂ):0 ≤ probs f K ψ := by unfold probs en; exact Finset.sum_nonneg fun _ _=>Complex.normSq_nonneg _
    have h0:0≤∑ i,∑ j,if i=j then 0 else probs f (unitEntry j i) ψ :=
      Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>by split <;> first | exact le_rfl | apply hh
    unfold filterScore; linarith [hh (Matrix.diagonal diagPhase)]
end
end NTag.Qutrit
