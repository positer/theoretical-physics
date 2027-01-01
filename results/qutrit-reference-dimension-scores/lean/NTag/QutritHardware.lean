import NTag.QutritPOVM
import NTag.Flag
namespace NTag.Qutrit
noncomputable section
open scoped BigOperators ComplexConjugate
def fourierRows : Matrix I3 I3 ℂ := ![![1,1,1],![1,omega,star omega],![omega,1,star omega]]
def invSqrt3 : ℂ := ((Real.sqrt 3/3:ℝ):ℂ)
def fourierU : Matrix I3 I3 ℂ := fun y x=> invSqrt3 * fourierRows y x
def fourierS : Joint I3 := fun Y Z=> if Y.2=Z.2 then fourierU Y.1 Z.1 else 0
theorem scale_square : invSqrt3*star invSqrt3=1/3 := by
  have h := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  simp only [invSqrt3,Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_mul,←Complex.ofReal_one,←Complex.ofReal_ofNat,←Complex.ofReal_div,Complex.ofReal_inj]
  nlinarith
theorem fourier_phase_diag (y:I3) : fourierRows y y=diagPhase y := by fin_cases y <;> rfl
theorem fourier_flat (x y:I3) : Sq (fourierU y x)=1/3 := by
  have h := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  rw [fourierU, map_mul]
  have hs:Sq invSqrt3=1/3 := by simp [Sq,invSqrt3,Complex.normSq_ofReal]
  rw [hs]
  fin_cases x <;> fin_cases y <;> norm_num [fourierRows,omega,Sq,Complex.star_def,Complex.normSq_apply] <;> nlinarith
theorem left_fourier_unitary : fourierU.conjTranspose*fourierU=1 := by
  have h := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  ext i j : 1
  simp only [Matrix.mul_apply,fourierU,Matrix.conjTranspose_apply,star_mul']
  have he : ∀ k,star invSqrt3 * star (fourierRows k i) * (invSqrt3 * fourierRows k j) =
      (1/3:ℂ) * (star (fourierRows k i) * fourierRows k j) := by
    intro k; rw [←scale_square]; ring
  simp_rw [he]; rw [←Finset.mul_sum]
  fin_cases i <;> fin_cases j <;> norm_num [fourierRows,omega,Matrix.one_apply,Fin.sum_univ_three,Complex.star_def,Complex.ext_iff,Complex.mul_re,Complex.mul_im] <;>
    first | constructor <;> nlinarith | nlinarith
theorem right_fourier_unitary : fourierU*fourierU.conjTranspose=1 := mul_eq_one_comm.mp left_fourier_unitary
theorem fourier_born (y x:I3) : born fourierS y x=1/3 := by
  simp [born,fourierS,Fintype.sum_bool,show Complex.normSq (fourierU y x)=1/3 from fourier_flat x y]
  <;> norm_num
theorem fourier_cross (y z:I3) : cross fourierS (fun _=>1) y z y z =
    (1/3:ℂ)*diagPhase y*star (diagPhase z) := by
  simp [cross,fourierS,Fintype.sum_bool,fourierU,fourier_phase_diag,star_mul']
  have hh : invSqrt3 * (starRingEnd ℂ) invSqrt3 = (3:ℂ)⁻¹ := by simpa only [Complex.star_def,one_div] using scale_square
  rw [←hh]; ring
def branch {r} (K:Matrix I3 I3 ℂ) (ψ:Matrix I3 (Fin r) ℂ) : Matrix (I3×Fin r) (I3×Fin r) ℂ :=
  fun Y Z=>(K*ψ) Y.1 Y.2 * star ((K*ψ) Z.1 Z.2)
def density7 {r} (ψ:Matrix I3 (Fin r) ℂ) : Matrix (I3×Fin r) (I3×Fin r) ℂ := fun Y Z=>
    (branch (Matrix.diagonal diagPhase) ψ Y Z + ∑ i,∑ j,if i=j then 0 else branch (unitEntry j i) ψ Y Z)/3
theorem entry_mul {r} (ψ:Matrix I3 (Fin r) ℂ) (j i y:I3) (a:Fin r) :
    (unitEntry j i*ψ) y a = if y=j then ψ i a else 0 := by
  simp [unitEntry,Matrix.mul_apply,ite_mul,ite_and,Finset.sum_ite_irrel]
theorem density7_entry {r} (ψ:Matrix I3 (Fin r) ℂ) (y z:I3) (a b:Fin r) :
    density7 ψ (y,a) (z,b) =
    ((1/3:ℂ)*diagPhase y*star (diagPhase z))*Flag.labelTerm ψ y z a b +
    (if y=z then ∑ x,if x=y then 0 else (1/3:ℂ)*Flag.labelTerm ψ x x a b else 0) := by
  have hs (i:I3) : (∑ j,if i=j then 0 else branch (unitEntry j i) ψ (y,a) (z,b)) =
      if y=z then (if i=y then 0 else Flag.labelTerm ψ i i a b) else 0 := by
    simp only [branch,entry_mul,Flag.labelTerm]
    rw [Finset.sum_eq_single y]
    · by_cases h:y=z <;> by_cases e:i=y <;> simp [h,e,Ne.symm]
    · intro m _ hm; simp [Ne.symm hm]
    · simp
  unfold density7; simp_rw [hs]
  simp only [branch,Matrix.diagonal_mul,star_mul',Flag.labelTerm]
  by_cases h:y=z
  · simp only [h,ite_true]
    simp only [div_eq_mul_inv,add_mul,Finset.sum_mul,ite_mul,zero_mul]
    congr 1
    · ring
    · apply Finset.sum_congr rfl; intro x _; split <;> ring
  · simp [h]; ring
theorem raw_fourier_density7 {r} (u:ℂ) (hu:u^21=1) (hs:star u=u^20)
    (hp:∀ k:Fin 21,k.val≠0→u^k.val≠1) (tag:I3↪Fin 5) (ψ:Matrix I3 (Fin r) ℂ) :
    Flag.avgMatrix u tag fourierS (fun _=>1) ψ = density7 ψ := by
  ext ⟨y,a⟩ ⟨z,b⟩ : 1
  rw [density7_entry]
  simpa [Flag.avgMatrix, fourier_cross, fourier_born] using Flag.average_ref_entries u hu hs hp tag fourierS (fun _=>1) ψ y z a b
end
end NTag.Qutrit
