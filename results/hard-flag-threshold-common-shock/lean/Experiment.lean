import Leaves
import Threshold
open Set Finset MeasureTheory
namespace ARM05
noncomputable section
open ARM05.Leaves
abbrev MarginInterval := Set.Icc (0:ℝ) (1/2)

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E]
def boundedY (inc : V → Finset E) (h : ∀ i, (inc i).Nonempty) (z : E → MarginInterval) (i : V) : ℝ :=
  (inc i).inf' (h i) (fun e => (z e : ℝ))

omit [Fintype E] [Fintype V] [DecidableEq E] in
theorem boundedY_range (inc : V → Finset E) (h) (i : V) (z : E → MarginInterval) :
    boundedY inc h z i ∈ Set.Icc (0:ℝ) (1/2) := by
  constructor
  · exact Finset.le_inf' _ _ fun e _ => (z e).property.1
  · obtain ⟨e,he⟩ := h i
    exact (Finset.inf'_le (fun e => (z e : ℝ)) he).trans (z e).property.2

omit [Fintype E] [Fintype V] [DecidableEq E] in
theorem continuous_boundedY (inc : V → Finset E) (h) (i : V) :
    Continuous (fun z : E → MarginInterval => boundedY inc h z i) := by
  exact Continuous.finset_inf'_apply (h i) fun e _ => continuous_subtype_val.comp (continuous_apply e)

omit [DecidableEq E] in
theorem genuine_margin_integrable (inc : V → Finset E) (h)
    (μ : E → Measure MarginInterval) [∀ e, IsProbabilityMeasure (μ e)] :
    Integrable (fun z : E → MarginInterval => ∏ i, boundedY inc h z i) (Measure.pi μ) := by
  have hm : Continuous (fun z : E → MarginInterval => ∏ i, boundedY inc h z i) :=
    continuous_finsetProd _ fun i _ => continuous_boundedY inc h i
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  apply ae_of_all
  intro z
  rw [Real.norm_of_nonneg (Finset.prod_nonneg (fun i _ => (boundedY_range inc h i z).1))]
  apply Finset.prod_le_one₀ (fun i _ => (boundedY_range inc h i z).1)
  intro i _
  exact (boundedY_range inc h i z).2.trans (by norm_num)

omit [DecidableEq E] in
theorem genuine_mixed_readout (inc : V → Finset E) (h)
    (μ : E → Measure MarginInterval) [∀ e, IsProbabilityMeasure (μ e)] (R : ℕ) (hR : 0 < R) :
    (∫ z, (∫ w : V → Fin R → Bool, ∏ i, score (w i) ∂Measure.pi
        (fun i => block R (erasureP (boundedY inc h z i) (boundedY_range inc h i z)))) ∂Measure.pi μ)
         = ∫ z, ∏ i, boundedY inc h z i ∂Measure.pi μ := by
  apply mixed_score_average (Measure.pi μ) R hR

#print axioms boundedY_range
#print axioms continuous_boundedY
#print axioms genuine_margin_integrable
#print axioms genuine_mixed_readout
end
end ARM05

