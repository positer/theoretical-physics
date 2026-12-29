import CapUpper
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace ARM05.Cap
noncomputable section
/-- Projection of an actual finite independent tape, for any marginal laws.
Derived directly on measurable rectangles, rather than treating an observed
subset as a new hidden draw. -/
theorem project_iid {I X : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X]
    (μ:I→Measure X) [∀i,IsProbabilityMeasure (μ i)] (A:Finset I) :
    MeasurePreserving (fun (w:I→X) (i:A)=>w i) (Measure.pi μ) (Measure.pi (fun i:A=>μ i)) := by
  classical
  let p := fun (w:I→X) (i:A)=>w i
  have hm : Measurable p := measurable_pi_iff.mpr (fun i=>measurable_pi_apply (i:I))
  refine ⟨hm,?_⟩
  symm; apply Measure.pi_eq
  intro s hs
  let e := fun i:I => if h:i∈A then s ⟨i,h⟩ else Set.univ
  have he : p ⁻¹' (Set.univ.pi s) = Set.univ.pi e := by
    ext w; simp only [Set.mem_preimage,Set.mem_univ_pi]; constructor
    · intro h i; by_cases hi:i∈A
      · simpa [e,hi,p] using h ⟨i,hi⟩
      · simp [e,hi]
    · intro h i; simpa [e,i.property,p] using h (i:I)
  change (Measure.map p (Measure.pi μ)) _ = _
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),he,Measure.pi_pi]
  have eq := Fintype.prod_subtype_mul_prod_subtype (fun i:I=>i∈A) (fun i:I => μ i (e i))
  rw [←eq]
  have inE (i:A) : μ i (e i) = μ i (s i) := by simp only [e,dif_pos i.property]
  have outE (i:{j:I // j ∉ A}) : μ i (e i) = 1 := by simp only [e,dif_neg i.property,measure_univ]
  simp only [inE,outE,Finset.prod_const_one,mul_one]
  apply Finset.prod_congr _ (fun _ _ => rfl); ext i; simp
end
end ARM05.Cap
