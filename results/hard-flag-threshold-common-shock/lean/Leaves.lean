import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Finset Set
open scoped BigOperators unitInterval

namespace ARM05.Leaves
noncomputable section

/-- True means erasure; false means survival. -/
def signedLeaf (b : Bool) : ℝ := if b then -(1/2) else (1/2)
def erased (b : Bool) : ℝ := if b then 1 else 0

def erasureP (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) (1/2)) : unitInterval :=
  ⟨1/2 - y, by constructor <;> linarith [hy.1,hy.2]⟩

def coin (p : unitInterval) : Measure Bool := bernoulliMeasure true false p
instance (p : unitInterval) : IsProbabilityMeasure (coin p) := by
  unfold coin; infer_instance

def block (R : ℕ) (p : unitInterval) : Measure (Fin R → Bool) :=
  Measure.pi (fun _ : Fin R => coin p)
instance (R : ℕ) (p : unitInterval) : IsProbabilityMeasure (block R p) := by
  unfold block; infer_instance

def score {R : ℕ} (v : Fin R → Bool) : ℝ := (∑ r, signedLeaf (v r)) / R

theorem score_as_data {R : ℕ} (hR : 0 < R) (v : Fin R → Bool) :
    score v = 1/2 - (∑ r, erased (v r)) / R := by
  have h (r : Fin R) : signedLeaf (v r) = 1/2 - erased (v r) := by
    cases h : v r <;> norm_num [signedLeaf, erased]
  have hr : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  simp only [score,h,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem leaf_expectation (p : unitInterval) : ∫ b, signedLeaf b ∂coin p = 1/2 - (p:ℝ) := by
  rw [coin, integral_bernoulliMeasure]; simp [signedLeaf]; ring

theorem repeated_expectation (R : ℕ) (hR : 0 < R) (p : unitInterval) :
    ∫ v, score v ∂block R p = 1/2 - (p : ℝ) := by
  have hcoord (r : Fin R) : ∫ v, signedLeaf (v r) ∂block R p = 1/2 - (p:ℝ) := by
    let φ : (Fin R → Bool) → Bool := Function.eval r
    have hp : MeasurePreserving φ (block R p) (coin p) :=
      measurePreserving_eval (fun _ : Fin R => coin p) r
    calc ∫ v, signedLeaf (v r) ∂block R p = ∫ b, signedLeaf b ∂Measure.map φ (block R p) := by
           exact (integral_map hp.measurable.aemeasurable (Integrable.of_finite.aestronglyMeasurable (f := signedLeaf))).symm
         _ = _ := by rw [hp.map_eq, leaf_expectation]
  unfold score
  rw [integral_div, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hr : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  field_simp

/-- Complete finite physical bit words, independent across sites conditional on the SAME vector y.
    A named subset can itself be the finite index type. No independence of latent margins is used. -/
theorem actual_mixed_score {V : Type*} [Fintype V] (R : ℕ) (hR : 0 < R)
    (y : V → ℝ) (hy : ∀ i, y i ∈ Set.Icc (0:ℝ) (1/2)) :
    (∫ w : V → Fin R → Bool, ∏ i, score (w i)
      ∂Measure.pi (fun i : V => block R (erasureP (y i) (hy i)))) = ∏ i, y i := by
  rw [integral_fintype_prod_eq_prod (fun _ : V => @score R)]
  apply Finset.prod_congr rfl
  intro i _
  rw [repeated_expectation R hR]; simp [erasureP]

/-- The iterated expectation for an arbitrary common latent sample law; equality of
    functions is pointwise before the outer integration, not an independence assumption. -/
theorem mixed_score_average {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] (μ : Measure Ω)
    (R : ℕ) (hR : 0 < R) (y : Ω → V → ℝ) (hy : ∀ z i, y z i ∈ Set.Icc (0:ℝ) (1/2)) :
    (∫ z, (∫ w : V → Fin R → Bool, ∏ i, score (w i)
      ∂Measure.pi (fun i : V => block R (erasureP (y z i) (hy z i)))) ∂μ) =
      ∫ z, ∏ i, y z i ∂μ := by
  simp_rw [actual_mixed_score R hR]

#print axioms score_as_data
#print axioms leaf_expectation
#print axioms repeated_expectation
#print axioms actual_mixed_score
#print axioms mixed_score_average
end
end ARM05.Leaves

