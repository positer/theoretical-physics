import NTag.QutritHardware
import NTag.QutritRoot
namespace NTag.Qutrit
noncomputable section
open scoped BigOperators ComplexConjugate
abbrev H (r:ℕ) := I3×Fin r
def tag3 : I3 ↪ Fin 5 := Fin.castLEEmb (by decide)
def physicalOutput {r} (ψ:Matrix I3 (Fin r) ℂ) := Flag.avgMatrix root21 tag3 fourierS (fun _=>1) ψ
theorem physical_output_is_seven {r} (ψ:Matrix I3 (Fin r) ℂ) : physicalOutput ψ=density7 ψ :=
    raw_fourier_density7 root21 root21_pow root21_star root21_no tag3 ψ
/-- Matrix expectation, summed over all registered rows of one detector. -/
def measure {r s} (f:Fin s→Matrix I3 (Fin r) ℂ) (M:Matrix (H r) (H r) ℂ) : ℂ :=
    ∑ k,∑ y,∑ z,M y z * star (vec (f k) y) * vec (f k) z
theorem measure_branch {r s} (f:Fin s→Matrix I3 (Fin r) ℂ) (K:Matrix I3 I3 ℂ)
    (ψ:Matrix I3 (Fin r) ℂ) : measure f (branch K ψ)=(probs f K ψ:ℂ) := by
  simp only [measure,probs,en,Complex.ofReal_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [←Complex.mul_conj]
  simp only [amplitude,ov,branch,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,
    Complex.star_def,RingHomCompTriple.comp_apply,RingHom.id_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro z _
  ring
theorem measure_linear {r s} (f:Fin s→Matrix I3 (Fin r) ℂ)
    (c:ℂ) (M N:Matrix (H r) (H r) ℂ) :
    measure f (c • M + N) = c*measure f M + measure f N := by
  simp only [measure, Matrix.add_apply, Matrix.smul_apply,smul_eq_mul,add_mul,
    Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
theorem measure_sum {r s} {α:Type*} (f:Fin s→Matrix I3 (Fin r) ℂ) (T:Finset α)
    (g:α→Matrix (H r) (H r) ℂ) : measure f (∑ k ∈ T,g k)=∑ k ∈ T,measure f (g k) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [measure]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    simpa [ih] using measure_linear f 1 (g a) (∑ k ∈ S,g k)
theorem density_as_matrices {r} (ψ:Matrix I3 (Fin r) ℂ) :
    density7 ψ = (1/3:ℂ) • (branch (Matrix.diagonal diagPhase) ψ +
       ∑ i,∑ j,if i=j then 0 else branch (unitEntry j i) ψ) := by
  ext y z : 1
  simp [density7,Matrix.sum_apply,div_eq_mul_inv,mul_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  by_cases h:i=j <;> simp [h]
theorem measure_physical {r s} (f:Fin s→Matrix I3 (Fin r) ℂ) (ψ:Matrix I3 (Fin r) ℂ) :
    measure f (physicalOutput ψ) =
      (((probs f (Matrix.diagonal diagPhase) ψ+∑ i,∑ j,if i=j then 0 else probs f (unitEntry j i) ψ)/3:ℝ):ℂ) := by
  have zeroM : measure f 0=0 := by simp [measure]
  have plus (M N:Matrix (H r) (H r) ℂ) : measure f (M+N)=measure f M+measure f N := by
    simpa using measure_linear f 1 M N
  have times (c:ℂ) (M:Matrix (H r) (H r) ℂ) : measure f (c • M)=c*measure f M := by
    simpa [zeroM] using measure_linear f c M 0
  rw [physical_output_is_seven,density_as_matrices,times,plus,measure_branch,measure_sum]
  simp_rw [measure_sum]
  simp only [apply_ite (measure f),zeroM,measure_branch,Complex.ofReal_div,Complex.ofReal_add,
    Complex.ofReal_sum,Complex.ofReal_ofNat,apply_ite Complex.ofReal,Complex.ofReal_zero]
  ring
def rawContrast {r s} (f:Fin s→Matrix I3 (Fin r) ℂ) (ψ:Matrix I3 (Fin r) ℂ) :=
    (measure f (branch 1 ψ) - measure f (physicalOutput ψ)).re
theorem raw_score {r s} (f:Fin s→Matrix I3 (Fin r) ℂ) (ψ:Matrix I3 (Fin r) ℂ) :
    rawContrast f ψ=filterScore f ψ := by simp only [rawContrast,measure_branch,measure_physical,←Complex.ofReal_sub,Complex.ofReal_re,filterScore]
def RawScores (r:ℕ) : Set ℝ := {q | ∃ n s:ℕ,∃ w:Fin n→ℝ,∃ ψ:Fin n→Matrix I3 (Fin r) ℂ,
    ∃ f:Fin s→Matrix I3 (Fin r) ℂ,IsFilter f ∧ (∀ i,frob (ψ i)=1) ∧
    (∀ i,0≤w i) ∧ (∑ i,w i)=1 ∧ (∑ i,w i*rawContrast f (ψ i))=q}
theorem raw_all_measurements : IsGreatest (RawScores 1) (7/9) ∧
    IsGreatest (RawScores 2) (17/18) ∧ IsGreatest (RawScores 3) 1 := by
  have h (r:ℕ) : RawScores r=EnsembleScores r := by simp only [RawScores,EnsembleScores,raw_score]
  simpa only [h] using arbitrary_filter_maxima
end
end NTag.Qutrit
