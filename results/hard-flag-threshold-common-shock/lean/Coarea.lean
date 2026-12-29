import Threshold
import Mathlib.MeasureTheory.Integral.Layercake
open Set Finset MeasureTheory
open scoped BigOperators
namespace ARM05.Slices
noncomputable section
open Classical
private def strip (a t : ℝ) := (Ioc 0 a).indicator (fun _ => (1:ℝ)) t
private theorem strip_int (a : ℝ) (ha : 0 ≤ a) : ∫ t, strip a t = a := by
  change ∫ t, (Ioc 0 a).indicator (1 : ℝ → ℝ) t = a
  rw [
      integral_indicator_one measurableSet_Ioc,Real.volume_real_Ioc_of_le ha,sub_zero]
private theorem strip_L1 (a : ℝ) : Integrable (strip a) := by
  exact (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))

variable {V E E' : Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
  [DecidableEq V]

def edgePeak (inc : V → Finset E) (A : Finset V) (h : V → ℝ) (e : E) : ℝ :=
  (insert 0 ((A.filter (fun i => e ∈ inc i)).image h)).max' (by simp)
def exponent (inc : V → Finset E) (A : Finset V) (h : V → ℝ) : ℝ :=
  ∑ e, edgePeak inc A h e

omit [Fintype E] [DecidableEq V] in
theorem edgePeak_nonneg (inc : V → Finset E) (A : Finset V) (h : V → ℝ) (e : E) :
    0 ≤ edgePeak inc A h e := by
  unfold edgePeak
  exact le_max' _ _ (by simp)

omit [Fintype E] [DecidableEq V] in
theorem threshold_iff (inc : V → Finset E) (A : Finset V) (h : V → ℝ) (e : E)
    {t : ℝ} (ht : 0<t) :
    t ≤ edgePeak inc A h e ↔ e ∈ touched inc (A.filter (fun i => t ≤ h i)) := by
  unfold edgePeak
  unfold Finset.max'; rw [Finset.le_sup'_iff]
  simp only [id_eq, touched,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_insert,Finset.mem_image]
  constructor
  · rintro ⟨x,hx,hx'⟩
    rcases hx with rfl | ⟨i,⟨hi,he⟩,rfl⟩
    · linarith
    · exact ⟨i,⟨hi,hx'⟩,he⟩
  · rintro ⟨i,⟨hi,hh⟩,he⟩
    exact ⟨h i,Or.inr ⟨i,⟨hi,he⟩,rfl⟩,hh⟩

def layer (inc : V → Finset E) (A : Finset V) (h : V → ℝ) (t : ℝ) : ℝ :=
  if 0<t then ((touched inc (A.filter (fun i => t ≤ h i))).card : ℝ) else 0

theorem layer_eq (inc : V → Finset E) (A : Finset V) (h : V → ℝ) (t : ℝ) :
    layer inc A h t = ∑ e, strip (edgePeak inc A h e) t := by
  by_cases ht : 0 < t
  · simp only [layer,strip,Set.indicator,Set.mem_Ioc,ht,true_and,
      threshold_iff inc A h _ ht]
    simp
  · simp [layer,ht,strip,Set.indicator]

theorem finite_coarea (inc : V → Finset E) (A : Finset V) (h : V → ℝ) :
    ∫ t, layer inc A h t = exponent inc A h := by
  simp_rw [layer_eq]
  rw [integral_finsetSum _ (fun e _ => strip_L1 _)]
  exact Finset.sum_congr rfl (fun e _ => strip_int _ (edgePeak_nonneg _ _ _ _))

theorem layer_L1 (inc : V → Finset E) (A : Finset V) (h : V → ℝ) :
    Integrable (layer inc A h) := by
  have he : layer inc A h = fun t => ∑ e, strip (edgePeak inc A h e) t :=
    funext (layer_eq inc A h)
  rw [he]; exact integrable_finsetSum _ fun e _ => strip_L1 _

/-- If every strictly smaller hit count agrees, the entire difference of log-survival
exponents is exactly the top hit-count difference times the smallest cutoff hazard.
This does not require candidate feasibility at any intermediate integer count. -/
theorem triangular (g : V → Finset E) (g' : V → Finset E') (A : Finset V)
    (hA : A.Nonempty) (h : V → ℝ) (hh : ∀ i ∈ A, 0 ≤ h i)
    (proper : ∀ B : Finset V, B ⊂ A → (touched g B).card = (touched g' B).card) :
    exponent g A h - exponent g' A h =
      (((touched g A).card : ℝ) - ((touched g' A).card : ℝ)) * A.inf' hA h := by
  let m := A.inf' hA h
  let d : ℝ := (touched g A).card - ((touched g' A).card : ℝ)
  have hm : 0 ≤ m := le_inf' _ _ hh
  have pw (t : ℝ) : layer g A h t - layer g' A h t = d * strip m t := by
    by_cases ht : 0<t
    · by_cases hb : t ≤ m
      · have eq : A.filter (fun i => t ≤ h i) = A := by
          apply filter_eq_self.mpr
          exact fun i hi => hb.trans (inf'_le _ hi)
        simp [layer,strip,Set.indicator,ht,hb,eq,d]
      · have hsub : A.filter (fun i => t ≤ h i) ⊂ A := by
          apply ssubset_iff_subset_ne.mpr
          refine ⟨filter_subset _ _,?_⟩
          intro he
          apply hb
          apply le_inf' _ _
          intro i hi
          exact (mem_filter.mp (show i ∈ A.filter (fun i => t ≤ h i) from he.symm ▸ hi)).2
        have hc := proper _ hsub
        simp [layer, strip, Set.indicator,ht,hb,hc]
    · simp [layer,strip,Set.indicator,ht]
  calc
    _ = ∫ t, (layer g A h t - layer g' A h t) := by
          rw [integral_sub (layer_L1 _ _ _) (layer_L1 _ _ _), finite_coarea, finite_coarea]
    _ = ∫ t, d * strip m t := by simp_rw [pw]
    _ = d*m := by rw [integral_const_mul,strip_int m hm]

#print axioms edgePeak_nonneg
#print axioms threshold_iff
#print axioms layer_eq
#print axioms finite_coarea
#print axioms layer_L1
#print axioms triangular
end
end ARM05.Slices
