import Moment
import Experiment
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators unitInterval
namespace ARM05.Physical
open ARM05.Leaves
noncomputable section
variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]

/-- Every word has a measurable mass, hence the law is measurable on this finite outcome space. -/
theorem measurable_law_of_atoms {O : Type*} [Fintype O] [MeasurableSpace O] [MeasurableSingletonClass O]
    (ν : Ω → Measure O) (h : ∀ w, Measurable fun z => ν z {w}) : Measurable ν := by
  classical
  rw [Measure.measurable_measure]
  intro s _
  let S := s.toFinite.toFinset
  have he (z : Ω) : ν z s = ∑ w ∈ S, ν z {w} := by simp [S]
  simp_rw [he]
  exact Finset.measurable_fun_sum _ fun w _ => h w

theorem measurable_coin_atom (b : Bool) : Measurable (fun (p : unitInterval) => coin p {b}) := by
  cases b <;> simp [coin,bernoulliMeasure_apply _ (MeasurableSet.singleton _)] <;> fun_prop

/-- Genuine conditional channel: sites share a latent draw; individual leaf erasures are conditionally Bernoulli. -/
def channel (R : ℕ) (p : Ω → V → unitInterval) (hp : ∀ i, Measurable fun z => p z i) :
    Kernel Ω (V → Fin R → Bool) where
  toFun z := Measure.pi (fun i => block R (p z i))
  measurable' := by
    classical
    apply measurable_law_of_atoms
    intro w
    simp only [Measure.pi_singleton,block]
    exact Finset.measurable_fun_prod _ fun i _ => Finset.measurable_fun_prod _ fun r _ =>
      (measurable_coin_atom (w i r)).comp (hp i)

instance (R : ℕ) (p : Ω → V → unitInterval) (hp) : IsMarkovKernel (channel R p hp) :=
  ⟨fun z => inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i => block R (p z i))))⟩

/-- The latent sample is not an observation: only the finite output word enters this measure. -/
def law (μ : Measure Ω) (R : ℕ) (p : Ω → V → unitInterval) (hp : ∀ i, Measurable fun z => p z i) :
    Measure (V → Fin R → Bool) := channel R p hp ∘ₘ μ

instance (μ : Measure Ω) [IsProbabilityMeasure μ] (R : ℕ) (p : Ω → V → unitInterval) (hp : ∀ i, Measurable fun z => p z i) :
    IsProbabilityMeasure (law μ R p hp) := by unfold law; infer_instance

theorem physical_integral (μ : Measure Ω) [IsProbabilityMeasure μ] (R : ℕ)
    (p : Ω → V → unitInterval) (hp) (f : (V → Fin R → Bool) → ℝ) :
    ∫ w, f w ∂law μ R p hp = ∫ z, ∫ w, f w ∂Measure.pi (fun i => block R (p z i)) ∂μ := by
  rw [law,Measure.comp_eq_comp_const_apply,Kernel.integral_comp Integrable.of_finite]
  rfl

omit [Fintype V] in
theorem measurable_erasure (y : Ω → V → ℝ) (hy : ∀ z i, y z i ∈ Icc (0:ℝ) (1/2))
    (hm : ∀ i, Measurable fun z => y z i) (i : V) :
    Measurable (fun z => erasureP (y z i) (hy z i)) := by
  exact (measurable_const.sub (hm i)).subtype_mk

def moment {R : ℕ} (w : V → Fin R → Bool) : ℝ := ∏ i, score (w i)

variable (μ : Measure Ω) [IsProbabilityMeasure μ] {R : ℕ} (hR : 0 < R)
variable (y : Ω → V → ℝ) (hy : ∀ z i, y z i ∈ Icc (0:ℝ) (1/2)) (hm : ∀ i, Measurable fun z => y z i)
abbrev observed (μ : Measure Ω) (R : ℕ) (y : Ω → V → ℝ) (hy) (hm) :=
  law μ R (fun z i => erasureP (y z i) (hy z i)) (measurable_erasure y hy hm)

include hR
theorem moment_mean :
    ∫ w, moment w ∂observed μ R y hy hm = ∫ z, ∏ i, y z i ∂μ := by
  rw [physical_integral]
  exact mixed_score_average μ R hR y hy

theorem moment_second :
    ∫ w, (moment w)^2 ∂observed μ R y hy hm =
    ∫ z, ∏ i, ((y z i)^2 + (1/4 - (y z i)^2)/R) ∂μ := by
  rw [physical_integral]
  simp_rw [moment,product_score_second R hR]

theorem moment_variance :
    variance (@moment V _ R) (observed μ R y hy hm) =
    (∫ z, ∏ i, ((y z i)^2 + (1/4 - (y z i)^2)/R) ∂μ) - (∫ z, ∏ i, y z i ∂μ)^2 := by
  rw [variance_eq_sub (finite_mem2 _ _), moment_mean μ hR y hy hm]
  congr 1
  exact moment_second μ hR y hy hm

#print axioms measurable_law_of_atoms
#print axioms measurable_coin_atom
#print axioms physical_integral
#print axioms measurable_erasure
#print axioms moment_mean
#print axioms moment_second
#print axioms moment_variance
end
end ARM05.Physical
