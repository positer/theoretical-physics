import Threshold
import Mathlib.Probability.Moments.SubGaussian
open Set Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
namespace ARM05
noncomputable section
/-- Empirical raw bit, with one fresh latent sample per shot. -/
def bit {Ω : Type*} (s : Set Ω) : Ω → ℝ := s.indicator (fun _ => (1:ℝ))

theorem shot_upper_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Set Ω) (hs : MeasurableSet s) (N : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    (Measure.pi (fun _ : Fin N => μ)).real
       {w | u ≤ ∑ i, (bit s (w i) - μ.real s)} ≤ Real.exp (-(u^2)/(2*((N:ℝ)/4))) := by
  let f : Ω → ℝ := fun w => bit s w - μ.real s
  have hm : Measurable (bit s) := measurable_const.indicator hs
  have hfm : Measurable f := hm.sub measurable_const
  have hi : ∫ z, bit s z ∂μ = μ.real s := integral_indicator_one hs
  have hb : ∀ᵐ z ∂μ, bit s z ∈ Set.Icc (0:ℝ) 1 := ae_of_all _ fun z => by
    by_cases hz : z ∈ s <;> simp [bit, hz]
  have hsg : HasSubgaussianMGF f (1/4 : ℝ≥0) μ := by
    have h := hasSubgaussianMGF_of_mem_Icc hm.aemeasurable hb
    rw [hi] at h
    norm_num at h
    exact h
  have hdep : iIndepFun (fun (i : Fin N) (w : Fin N → Ω) => f (w i))
      (Measure.pi (fun _ : Fin N => μ)) := iIndepFun_pi (fun _ => hfm.aemeasurable)
  have hg (i : Fin N) : HasSubgaussianMGF (fun w : Fin N → Ω => f (w i))
      (1/4 : ℝ≥0) (Measure.pi (fun _ : Fin N => μ)) := by
    have hp := measurePreserving_eval (fun _ : Fin N => μ) i
    apply HasSubgaussianMGF.of_map (X := f) (μ := Measure.pi (fun _ : Fin N => μ)) hp.measurable.aemeasurable
    rwa [hp.map_eq]
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s := Finset.univ)
      hdep (fun i _ => hg i) hu
  convert h using 1 <;> simp <;> ring

/-- Explicit tail for the empirical ideal flag centered at the true calibrated model probability.
    The same event theorem applies to the complement to give the other tail. -/
theorem ideal_threshold_tail {E V : Type*} [DecidableEq E] [Fintype E]
    (inc : V → Finset E) (hc : ∀ i, (inc i).Nonempty) (A : Finset V) (t D : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (ht : (μ (Set.Ioi t)).toReal = Real.exp (-1/D))
    (N : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    (Measure.pi (fun _ : Fin N => Measure.pi (fun _ : E => μ))).real
       {w | u ≤ ∑ i, (bit (good inc hc A (fun _ => t)) (w i) -
           Real.exp (-((touched inc A).card : ℝ)/D))} ≤ Real.exp (-(u^2)/(2*((N:ℝ)/4))) := by
  have hm : MeasurableSet (good inc hc A (fun _ => t)) := by
    rw [equal_box]
    exact MeasurableSet.pi (touched inc A).countable_toSet fun _ _ => measurableSet_Ioi
  have h := shot_upper_tail (Measure.pi (fun _ : E => μ)) _ hm N u hu
  simpa only [measureReal_def, calibrated_prob inc hc A t D μ ht] using h

#print axioms shot_upper_tail
#print axioms ideal_threshold_tail
end
end ARM05

