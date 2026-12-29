import Project
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators unitInterval
namespace ARM05.Cap
noncomputable section
open Classical ARM05.Physical ARM05.Leaves
variable {V E E' : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype E'] [DecidableEq E']

instance readProb (ν : Measure ARM05.MarginInterval) [IsProbabilityMeasure ν]
    (g : V → Finset E) (A : Finset V) (R : ℕ) : IsProbabilityMeasure (read ν g A R) := by
  unfold read; infer_instance

/-- Local equivalence of the active independent shock columns, allowing
a different bijection for each queried label subset. -/
theorem read_reindex (ν : Measure ARM05.MarginInterval) [IsProbabilityMeasure ν]
    (g : V → Finset E) (g' : V → Finset E') (A : Finset V) (R : ℕ) (e : E ≃ E')
    (localE : ∀ i ∈ A, (g i).map e.toEmbedding = g' i) :
    read ν g A R = read ν g' A R := by
  let φ := MeasurableEquiv.piCongrLeft (fun _ : E' => ARM05.MarginInterval) e
  have hp := measurePreserving_piCongrLeft (fun _ : E' => ν) e
  have eqY (z : E → ARM05.MarginInterval) (i : A) : graphY g' (φ z) i = graphY g z i := by
    unfold graphY; rw [←localE i i.property]
    by_cases hn : (g (i:V)).Nonempty
    · simp only [Finset.map_nonempty,hn,dif_pos,Finset.inf'_map]
      congr 1; funext x; change ((φ z (e x)):ℝ) = (z x:ℝ)
      rw [show φ z (e x) = z x from MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : E' => ARM05.MarginInterval) e z x]
    · simp [Finset.map_nonempty,hn]
  have eqInt (f : (A → Fin R → Bool) → ℝ) :
      ∫ w, f w ∂read ν g A R = ∫ w, f w ∂read ν g' A R := by
    unfold read; rw [physical_integral,physical_integral]
    let F := fun z : E' → ARM05.MarginInterval => ∫ w, f w ∂Measure.pi (fun i:A =>
      block R (erasureP (graphY g' z i) (graphY_range g' z i)))
    change _ = ∫ z,F z ∂Measure.pi (fun _ : E' => ν)
    rw [←hp.integral_comp' F]
    apply integral_congr_ae; apply ae_of_all; intro z
    have pq (i:A) : erasureP (graphY g z i) (graphY_range g z i) =
        erasureP (graphY g' (φ z) i) (graphY_range g' (φ z) i) := by
      apply Subtype.ext; simp only [erasureP,eqY]
    change _ = ∫ w, f w ∂Measure.pi (fun i:A => block R (erasureP (graphY g' (φ z) i) _))
    simp_rw [←pq]
  apply MeasureTheory.ext_iff_measureReal_singleton.mpr; intro w
  simpa only [integral_indicator_one (MeasurableSet.singleton w)] using eqInt (({w} : Set _).indicator 1)

/-- A restriction of the single common full snapshot is distributed as an
actual experiment which only queried the selected sites. -/
theorem read_projection (ν : Measure ARM05.MarginInterval) [IsProbabilityMeasure ν]
    (g : V → Finset E) (A : Finset V) (R : ℕ) :
    (observed (Measure.pi (fun _ : E => ν)) R (graphY g) (graphY_range g) (graphY_meas g)).map
      (fun w (i:A) => w (i:V)) = read ν g A R := by
  let proj := fun (w : V → Fin R → Bool) (i:A) => w (i:V)
  have hm : Measurable proj := measurable_of_finite _
  have eqInt (f : (A → Fin R → Bool) → ℝ) :
      ∫ w,f (proj w) ∂observed (Measure.pi (fun _ : E => ν)) R (graphY g) (graphY_range g) (graphY_meas g)
      = ∫ w,f w ∂read ν g A R := by
    unfold read; rw [physical_integral,physical_integral]
    apply integral_congr_ae; apply ae_of_all; intro z
    let η := fun i:V => block R (erasureP (graphY g z i) (graphY_range g z i))
    letI (i:V) : IsProbabilityMeasure (η i) := by dsimp [η]; infer_instance
    have hp : MeasurePreserving proj (Measure.pi η) (Measure.pi (fun i:A => η i)) := project_iid η A
    change ∫ w,f (proj w) ∂Measure.pi η = ∫ w,f w ∂Measure.pi (fun i:A => η i)
    rw [←hp.map_eq]; exact (integral_map hp.measurable.aemeasurable Integrable.of_finite.aestronglyMeasurable).symm
  letI : IsProbabilityMeasure ((observed (Measure.pi (fun _ : E => ν)) R (graphY g) (graphY_range g) (graphY_meas g)).map proj) := by infer_instance
  change (Measure.map proj _)=_
  apply MeasureTheory.ext_iff_measureReal_singleton.mpr; intro w
  have h := eqInt (({w} : Set _).indicator 1)
  change (Measure.map proj _).real {w} = _
  rw [←integral_indicator_one (MeasurableSet.singleton w),integral_map hm.aemeasurable
    (Integrable.of_finite.aestronglyMeasurable)]
  simpa only [integral_indicator_one (MeasurableSet.singleton w)] using h

#print axioms read_reindex
#print axioms read_projection
end
end ARM05.Cap
