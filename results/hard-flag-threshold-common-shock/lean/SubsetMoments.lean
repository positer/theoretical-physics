import Median
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators unitInterval
namespace ARM05.Physical
noncomputable section
open ARM05.Leaves

variable {V E Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]

/-- Unconnected vertices retain the deterministic maximum permitted margin. -/
def graphY (inc : V → Finset E) (z : E → ARM05.MarginInterval) (i : V) : ℝ :=
  if h : (inc i).Nonempty then (inc i).inf' h fun e => (z e : ℝ) else 1/2

theorem graphY_range (inc : V → Finset E) (z : E → ARM05.MarginInterval) (i : V) :
    graphY inc z i ∈ Icc (0:ℝ) (1/2) := by
  classical
  by_cases h : (inc i).Nonempty
  · rw [graphY, dif_pos h]
    constructor
    · exact Finset.le_inf' _ _ (fun e _ => (z e).property.1)
    · obtain ⟨e,he⟩ := h
      exact (Finset.inf'_le _ he).trans (z e).property.2
  · simp [graphY,h]

theorem graphY_meas [Fintype E] (inc : V → Finset E) (i : V) :
    Measurable (fun z : E → ARM05.MarginInterval => graphY inc z i) := by
  classical
  by_cases h : (inc i).Nonempty
  · simp only [graphY, dif_pos h]
    exact (Continuous.finset_inf'_apply h fun e _ =>
      continuous_subtype_val.comp (continuous_apply e)).measurable
  · simp only [graphY,dif_neg h]; exact measurable_const

/-- All subset statistics are functions of the SAME finite physical word. -/
def subscore {R : ℕ} (A : Finset V) (w : V → Fin R → Bool) : ℝ := ∏ i ∈ A, score (w i)

def target (μ : Measure Ω) (y : Ω → V → ℝ) (A : Finset V) : ℝ :=
  ∫ z, ∏ i ∈ A, y z i ∂μ

def noise2 (μ : Measure Ω) (R : ℕ) (y : Ω → V → ℝ) (A : Finset V) : ℝ :=
  (∫ z, ∏ i ∈ A, ((y z i)^2+(1/4-(y z i)^2)/R) ∂μ) - (target μ y A)^2

variable (μ : Measure Ω) [IsProbabilityMeasure μ] {R : ℕ} (hR : 0<R)
    (y : Ω → V → ℝ) (hy : ∀ z i, y z i ∈ Icc (0:ℝ) (1/2))
    (hm : ∀ i, Measurable fun z => y z i) (A : Finset V)
include hR

theorem sub_mean :
    ∫ w, subscore A w ∂observed μ R y hy hm = target μ y A := by
  rw [physical_integral]; unfold target
  apply integral_congr_ae
  apply ae_of_all
  intro z
  let f (i : V) (v : Fin R → Bool) : ℝ := if i ∈ A then score v else 1
  have eq1 (w : V → Fin R → Bool) : subscore A w = ∏ i, f i (w i) := by simp [f,subscore]
  simp_rw [eq1]
  rw [integral_fintype_prod_eq_prod f]
  have eq2 (i : V) : (∫ v, f i v ∂block R (erasureP (y z i) (hy z i))) =
      if i ∈ A then y z i else 1 := by
    by_cases hi : i ∈ A
    · simp [f,hi,repeated_expectation R hR,erasureP]
    · simp [f,hi]
  simp only [eq2, Finset.prod_ite_mem_eq]

theorem sub_second :
    ∫ w, (subscore A w)^2 ∂observed μ R y hy hm =
      ∫ z, ∏ i ∈ A, ((y z i)^2+(1/4-(y z i)^2)/R) ∂μ := by
  rw [physical_integral]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  let f (i : V) (v : Fin R → Bool) : ℝ := if i ∈ A then score v ^ 2 else 1
  have eq1 (w : V → Fin R → Bool) : (subscore A w)^2 = ∏ i, f i (w i) := by
    simp [f,subscore,Finset.prod_pow]
  simp_rw [eq1]; rw [integral_fintype_prod_eq_prod f]
  have eq2 (i : V) : (∫ v, f i v ∂block R (erasureP (y z i) (hy z i))) =
      if i ∈ A then ((y z i)^2+(1/4-(y z i)^2)/R) else 1 := by
    by_cases hi : i ∈ A
    · simp [f,hi,score_second R hR]
    · simp [f,hi]
  simp only [eq2,Finset.prod_ite_mem_eq]

theorem sub_variance :
    variance (subscore (R:=R) A) (observed μ R y hy hm) = noise2 μ R y A := by
  rw [variance_eq_sub (finite_mem2 _ _),sub_mean μ hR y hy hm A]
  unfold noise2
  congr 1
  exact sub_second μ hR y hy hm A

theorem sub_block_error {N : ℕ} (hN : 0<N) (u : ℝ) (hu : 0<u) :
    (Measure.pi fun _ : Fin N => observed μ R y hy hm).real
      {w | u ≤ |sampleMean (subscore A) w - target μ y A|} ≤ noise2 μ R y A / N / u^2 := by
  let ν := observed μ R y hy hm
  have hc := meas_ge_le_variance_div_sq
    (finite_mem2 (Measure.pi (fun _ : Fin N => ν)) (@sampleMean _ (subscore (R:=R) A) N)) hu
  rw [mean_iid ν _ hN,sub_mean μ hR y hy hm A,variance_iid ν _ hN,
      sub_variance μ hR y hy hm A] at hc
  have hn : 0 ≤ noise2 μ R y A := by
    rw [←sub_variance μ hR y hy hm A]; exact variance_nonneg _ _
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hc).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

#print axioms graphY_range
#print axioms graphY_meas
#print axioms sub_mean
#print axioms sub_second
#print axioms sub_variance
#print axioms sub_block_error
end
end ARM05.Physical
