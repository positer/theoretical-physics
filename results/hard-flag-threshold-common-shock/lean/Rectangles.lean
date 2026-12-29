import SubsetMoments
import Coarea
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace ARM05.Rect
noncomputable section
open Classical ARM05.Physical ARM05.Slices

/-- Independent auxiliary integration variables, not extra observations. -/
def cut : Measure ℝ := (2:ℝ≥0∞) • volume.restrict (Ioo (0:ℝ) (1/2))
instance : IsProbabilityMeasure cut := ⟨by norm_num [cut,Real.volume_Ioo]; rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩

theorem cut_below (a : ℝ) (ha : a ∈ Icc (0:ℝ) (1/2)) : cut.real (Iio a) = 2*a := by
  have he : Iio a ∩ Ioo (0:ℝ) (1/2) = Ioo 0 a := by
    ext t; simp only [Set.mem_inter_iff,Set.mem_Iio,Set.mem_Ioo]
    constructor
    · exact fun h => ⟨h.2.1,h.1⟩
    · exact fun h => ⟨h.2,h.1,h.2.trans_le ha.2⟩
  unfold Measure.real cut
  rw [Measure.smul_apply,Measure.restrict_apply measurableSet_Iio,he,Real.volume_Ioo,sub_zero]
  simp [ENNReal.toReal_ofReal ha.1]

variable {V E Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
def above (A : Finset V) (y : Ω → V → ℝ) (t : V → ℝ) := {z | ∀ i ∈ A, t i < y z i}
def surv (μ : Measure Ω) (A : Finset V) (y : Ω → V → ℝ) (t : V → ℝ) := μ.real (above A y t)

private theorem above_meas (A : Finset V) (y : Ω → V → ℝ) (hm : ∀ i, Measurable (fun z => y z i)) (t : V → ℝ) :
    MeasurableSet (above A y t) := by
  unfold above; simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _hi =>
    measurableSet_lt measurable_const (hm i)

private theorem pair_meas (A : Finset V) (y : Ω → V → ℝ) (hm : ∀ i, Measurable (fun z => y z i)) :
    MeasurableSet {p : Ω × (V → ℝ) | ∀ i ∈ A, p.2 i < y p.1 i} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _hi =>
    measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) ((hm i).comp measurable_fst)

theorem lower_volume (A : Finset V) (y : V → ℝ) (hy : ∀ i, y i ∈ Icc (0:ℝ) (1/2)) :
    (Measure.pi (fun _ : V => cut)).real {t | ∀ i ∈ A, t i < y i} =
      2^A.card * ∏ i ∈ A, y i := by
  change (Measure.pi (fun _ : V => cut)).real ((A:Set V).pi fun i => Iio (y i)) = _
  rw [measureReal_def,Measure.pi_pi_finset,ENNReal.toReal_prod,←Finset.prod_const (b:=2),←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => cut_below _ (hy i))

private def both (A : Finset V) (y : Ω → V → ℝ) (z : Ω) (t : V → ℝ) : ℝ :=
  if ∀ i ∈ A, t i < y z i then 1 else 0

theorem layercake_moment (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Finset V) (y : Ω → V → ℝ)
    (hy : ∀ z i, y z i ∈ Icc (0:ℝ) (1/2)) (hm : ∀ i, Measurable fun z => y z i) :
    (∫ t, surv μ A y t ∂Measure.pi (fun _ : V => cut)) = 2^A.card * target μ y A := by
  let κ := Measure.pi (fun _ : V => cut)
  have hL (z : Ω) : (∫ t, both A y z t ∂κ) = 2^A.card * ∏ i ∈ A, y z i := by
    have he : both A y z = ({t : V → ℝ | ∀ i ∈ A, t i < y z i}).indicator (1 : (V → ℝ) → ℝ) := by
      funext t; by_cases h : ∀ i ∈ A, t i < y z i <;> simp [both,Set.indicator,h]
    have hme : MeasurableSet {t : V → ℝ | ∀ i ∈ A, t i < y z i} := by
      simp only [Set.ofPred_forall]; exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        measurableSet_lt (measurable_pi_apply i) measurable_const
    rw [he,integral_indicator_one hme]; exact lower_volume A (y z) (hy z)
  have hR (t : V → ℝ) : (∫ z, both A y z t ∂μ) = surv μ A y t := by
    have he (z : Ω) : both A y z t = (above A y t).indicator (1 : Ω → ℝ) z := by
      by_cases hz : z ∈ above A y t
      · have hh : ∀ i ∈ A, t i < y z i := hz
        rw [Set.indicator_of_mem hz]; exact if_pos hh
      · have hh : ¬∀ i ∈ A, t i < y z i := hz
        rw [Set.indicator_of_notMem hz]; exact if_neg hh
    simp_rw [he]; rw [integral_indicator_one (above_meas A y hm t)]; rfl
  have hI : Integrable (Function.uncurry (both A y)) (μ.prod κ) := by
    have he : Function.uncurry (both A y) = ({p : Ω × (V → ℝ) | ∀ i ∈ A, p.2 i < y p.1 i}).indicator (1 : Ω × (V → ℝ) → ℝ) := by
      funext p; by_cases h : ∀ i ∈ A, p.2 i < y p.1 i <;> simp [Function.uncurry,both,Set.indicator,h]
    rw [he]
    exact (integrable_indicator_iff (pair_meas A y hm)).mpr (integrable_const (1:ℝ)).integrableOn
  have hf := integral_integral_swap hI
  simp_rw [hL,hR] at hf
  rw [integral_const_mul] at hf
  exact hf.symm

theorem surv_meas (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Finset V) (y : Ω → V → ℝ)
    (hm : ∀ i, Measurable fun z => y z i) : Measurable (surv μ A y) := by
  let S := {p : (V → ℝ) × Ω | ∀ i ∈ A, p.1 i < y p.2 i}
  have hS : MeasurableSet S := (pair_meas A y hm).preimage measurable_swap
  exact (measurable_measure_prodMk_left hS).ennreal_toReal

theorem surv_L1 (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Finset V) (y : Ω → V → ℝ)
    (hm : ∀ i, Measurable fun z => y z i) :
    Integrable (surv μ A y) (Measure.pi (fun _ : V => cut)) := by
  apply Integrable.of_bound (surv_meas μ A y hm).aestronglyMeasurable 1
  apply ae_of_all; intro t
  unfold surv
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

theorem cut_ae : ∀ᵐ t ∂Measure.pi (fun _ : V => cut), ∀ i, t i ∈ Ioo (0:ℝ) (1/2) := by
  rw [Filter.eventually_all]
  intro i
  apply (Measure.tendsto_eval_ae_ae (μ:=fun _ : V => cut) (i:=i))
  rw [mem_ae_iff]; change cut ((Ioo (0:ℝ) (1/2))ᶜ) = 0
  simp [cut,Measure.restrict_apply measurableSet_Ioo.compl]

#print axioms cut_below
#print axioms lower_volume
#print axioms layercake_moment
#print axioms surv_meas
#print axioms surv_L1
#print axioms cut_ae
end
end ARM05.Rect
