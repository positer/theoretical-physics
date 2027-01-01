import CalDiskCore
import TwirlRoot
noncomputable section
namespace CalShear
open PhaseLC RetainedLC RawSection
open scoped BigOperators
/-- Complex five-point inverse Fourier synthesis, with a single set of
coefficients for all five frames. Group-character equality is proved in
Mathlib's fixed complex roots-of-unity model. -/
def coeff (f : ℕ→ℂ) (k : ℕ) : ℂ :=
  (∑ j ∈ Finset.range 5, f j * (zeta 5^(j:ℤ))^k) / 5
theorem synth (f : ℕ→ℂ) (n : ℕ) (hn : n<5) :
  (∑ k ∈ Finset.range 5, coeff f k * (zeta 5^(-(n:ℤ)))^k)=f n := by
  have hz := (zeta_primitive 5 (by decide)).ne_zero (by decide)
  have id (k j : ℕ) : (zeta 5^(j:ℤ))^k * (zeta 5^(-(n:ℤ)))^k =
        (zeta 5^((j:ℤ)-n))^k := by rw [←mul_pow,sub_eq_add_neg,zpow_add₀ hz]
  have swap : (∑ k∈Finset.range 5, coeff f k * (zeta 5^(-(n:ℤ)))^k) =
     (∑ j∈Finset.range 5, f j * (∑ k∈Finset.range 5, (zeta 5^((j:ℤ)-n))^k)) / 5 := by
    unfold coeff
    simp only [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    rw [←id]; ring
  rw [swap]
  have hker (j : ℕ) (hj : j∈Finset.range 5) :
     (∑ k∈Finset.range 5, (zeta 5^((j:ℤ)-n))^k) = if j=n then 5 else 0 := by
    rw [cyclic_character_sum 5 (by decide)]
    have hj5:=Finset.mem_range.mp hj
    have hw : ((5:ℤ)∣(j:ℤ)-n) ↔ j=n := by
      exact (narrow_dvd_iff 5 (by decide) (n:=(j:ℤ)) (n':=(n:ℤ)) (by rw [abs_lt]; omega)).trans (by simp)
    simp [hw]
  simp_rw [Finset.sum_congr rfl (fun j hj => congrArg (f j * ·) (hker j hj))]
  simp [mul_ite,hn]
theorem coeff_bound (f : ℕ→ℂ) (hf : ∀ j<5, ‖f j‖≤1) (k : ℕ) : ‖coeff f k‖≤1 := by
  have hz := (zeta_primitive 5 (by decide)).norm'_eq_one (by decide)
  have hsum := norm_sum_le (Finset.range 5) (fun j : ℕ => f j * (zeta 5^(j:ℤ))^k)
  have hle : (∑ j ∈ Finset.range 5, ‖f j * (zeta 5^(j:ℤ))^k‖) ≤ 5 := by
    calc _ ≤ ∑ _∈Finset.range 5, (1:ℝ) := by
           apply Finset.sum_le_sum; intro j hj
           simpa only [norm_mul,norm_pow,norm_zpow,hz,one_zpow,one_pow,mul_one] using hf j (Finset.mem_range.mp hj)
         _ = 5 := by norm_num
  have hfinal := hsum.trans hle
  simpa [coeff,norm_div,div_le_one] using hfinal

end CalShear
