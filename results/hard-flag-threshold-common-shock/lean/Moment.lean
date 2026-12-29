import Leaves
import Mathlib.Probability.Moments.Variance
open MeasureTheory ProbabilityTheory Finset Set
open scoped BigOperators unitInterval
namespace ARM05.Leaves
noncomputable section

theorem finite_mem2 {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq (Integrable.of_finite (f := f)).aestronglyMeasurable).2 Integrable.of_finite

theorem leaf_variance (p : unitInterval) :
    variance signedLeaf (coin p) = 1/4 - (1/2 - (p:ℝ))^2 := by
  rw [variance_eq_sub (finite_mem2 _ _), leaf_expectation]
  have hs : signedLeaf ^ 2 = fun _ : Bool => (1/4 : ℝ) := by
    funext b; cases b <;> norm_num [signedLeaf]
  rw [hs, integral_const, probReal_univ, one_smul]

theorem repeated_variance (R : ℕ) (hR : 0 < R) (p : unitInterval) :
    variance (@score R) (block R p) = (1/4 - (1/2 - (p:ℝ))^2) / R := by
  have hs : @score R = fun w : Fin R → Bool =>
      (∑ i : Fin R, (fun v : Fin R → Bool => signedLeaf (v i))) w * (R:ℝ)⁻¹ := by
    funext w; simp [score, div_eq_mul_inv]
  rw [hs, variance_mul_const, block, variance_sum_pi (X := fun _ : Fin R => signedLeaf)
      (fun _ => finite_mem2 _ _)]
  simp only [leaf_variance,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hr : (R:ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  field_simp

theorem score_second (R : ℕ) (hR : 0 < R) (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) (1/2)) :
    (∫ w, (score w)^2 ∂block R (erasureP y hy)) = y^2 + (1/4-y^2)/R := by
  have hv := repeated_variance R hR (erasureP y hy)
  rw [variance_eq_sub (finite_mem2 _ _), repeated_expectation R hR] at hv
  have hp : 1/2 - (erasureP y hy : ℝ) = y := by change 1/2 - (1/2 - y) = y; ring
  rw [hp] at hv
  rw [add_comm, ← sub_eq_iff_eq_add]
  exact hv

theorem product_score_second {V : Type*} [Fintype V] (R : ℕ) (hR : 0 < R)
    (y : V → ℝ) (hy : ∀ i, y i ∈ Set.Icc (0:ℝ) (1/2)) :
    (∫ w : V → Fin R → Bool, (∏ i, score (w i))^2
      ∂Measure.pi (fun i => block R (erasureP (y i) (hy i)))) =
      ∏ i, ((y i)^2 + (1/4-(y i)^2)/R) := by
  simp_rw [← Finset.prod_pow]
  rw [integral_fintype_prod_eq_prod (fun _ : V => fun w : Fin R → Bool => score w ^ 2)]
  exact Finset.prod_congr rfl fun i _ => score_second R hR _ _

#print axioms finite_mem2
#print axioms leaf_variance
#print axioms repeated_variance
#print axioms score_second
#print axioms product_score_second
end
end ARM05.Leaves

