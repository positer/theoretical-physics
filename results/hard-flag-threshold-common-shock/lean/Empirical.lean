import Physical
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval BigOperators
namespace ARM05.Physical
open ARM05.Leaves
noncomputable section
variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
/-- Each independent shot redraws the common shock as well as the leaf word. -/
def sampleMean {X : Type*} (f : X → ℝ) {N : ℕ} (w : Fin N → X) := (∑ j, f (w j)) / N

theorem mean_iid {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (ν : Measure X) [IsProbabilityMeasure ν] (f : X → ℝ) {N : ℕ} (hN : 0<N) :
    ∫ w, sampleMean f w ∂Measure.pi (fun _ : Fin N => ν) = ∫ x, f x ∂ν := by
  have hi (i : Fin N) : ∫ w, f (w i) ∂Measure.pi (fun _ : Fin N => ν) = ∫ x, f x ∂ν := by
    let h := measurePreserving_eval (fun _ : Fin N => ν) i
    calc ∫ w, f (w i) ∂Measure.pi (fun _ : Fin N => ν) =
           ∫ x, f x ∂Measure.map (Function.eval i) (Measure.pi (fun _ : Fin N => ν)) := by
             exact (integral_map h.measurable.aemeasurable (Integrable.of_finite (f:=f)).aestronglyMeasurable).symm
         _ = _ := by rw [h.map_eq]
  unfold sampleMean
  rw [integral_div,integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  simp only [hi,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

theorem variance_iid {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (ν : Measure X) [IsProbabilityMeasure ν] (f : X → ℝ) {N : ℕ} (hN : 0<N) :
    variance (@sampleMean X f N) (Measure.pi (fun _ : Fin N => ν)) = variance f ν / N := by
  have hs : @sampleMean X f N = fun w : Fin N → X =>
      (∑ i : Fin N, (fun v : Fin N → X => f (v i))) w * (N:ℝ)⁻¹ := by
    funext w; simp [sampleMean, div_eq_mul_inv]
  rw [hs,variance_mul_const,variance_sum_pi (X:=fun _ : Fin N => f) (fun _ => finite_mem2 _ _)]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

theorem physical_risk (μ : Measure Ω) [IsProbabilityMeasure μ] {R N : ℕ} (hR : 0<R) (hN : 0<N)
    (y : Ω → V → ℝ) (hy : ∀ z i, y z i ∈ Icc (0:ℝ) (1/2)) (hm : ∀ i, Measurable fun z => y z i)
    (u : ℝ) (hu : 0<u) :
    (Measure.pi (fun _ : Fin N => observed μ R y hy hm))
      {w | u ≤ |sampleMean moment w - ∫ z, ∏ i, y z i ∂μ|} ≤
    ENNReal.ofReal (((∫ z, ∏ i, ((y z i)^2 + (1/4 - (y z i)^2)/R) ∂μ) -
      (∫ z, ∏ i, y z i ∂μ)^2) / N / u^2) := by
  have hc := meas_ge_le_variance_div_sq
    (finite_mem2 (Measure.pi (fun _ : Fin N => observed μ R y hy hm)) (@sampleMean _ (@moment V _ R) N)) hu
  rw [mean_iid _ _ hN,moment_mean μ hR y hy hm,variance_iid _ _ hN,moment_variance μ hR y hy hm] at hc
  exact hc

/-- Instantiation by the actual shared-edge minima, not arbitrary fitted latent moments. -/
theorem shock_risk {E : Type*} [Fintype E] (inc : V → Finset E) (hi : ∀ i, (inc i).Nonempty)
    (μ : E → Measure ARM05.MarginInterval) [∀ e, IsProbabilityMeasure (μ e)]
    {R N : ℕ} (hR : 0<R) (hN : 0<N) (u : ℝ) (hu : 0<u) :
    let y := ARM05.boundedY inc hi
    let hy := fun z i => ARM05.boundedY_range inc hi i z
    let hm := fun i => (ARM05.continuous_boundedY inc hi i).measurable
    (Measure.pi (fun _ : Fin N => observed (Measure.pi μ) R y hy hm))
      {w | u ≤ |sampleMean moment w - ∫ z, ∏ i, y z i ∂Measure.pi μ|} ≤
      ENNReal.ofReal (((∫ z, ∏ i, ((y z i)^2 + (1/4 - (y z i)^2)/R) ∂Measure.pi μ) -
        (∫ z, ∏ i, y z i ∂Measure.pi μ)^2) / N / u^2) := by
  exact physical_risk (Measure.pi μ) hR hN _ _ _ u hu

#print axioms shock_risk
#print axioms mean_iid
#print axioms variance_iid
#print axioms physical_risk
end
end ARM05.Physical
