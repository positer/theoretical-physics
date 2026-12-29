import Coupling
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace ARM05.Cap
noncomputable section
open Classical ARM05.Physical ARM05.Leaves
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def live (g : V → Finset E) := Finset.univ.filter fun e => ∃ i,e∈g i
def trim (g : V → Finset E) (i : V) : Finset (live g) :=
  Finset.univ.filter fun e => (e:E)∈g i

theorem trim_live (g : V → Finset E) (e : live g) : ∃ i,e∈trim g i := by
  have h := (Finset.mem_filter.mp e.property).2
  simpa [trim] using h

theorem trim_map (g : V → Finset E) (i : V) :
    (trim g i).map (Function.Embedding.subtype _) = g i := by
  ext e; simp only [trim,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,
    Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨x,hx,rfl⟩; exact hx
  · intro he; exact ⟨⟨e,by simp [live]; exact ⟨i,he⟩⟩,he,rfl⟩

theorem trim_deg (g : V → Finset E) (i : V) : (trim g i).card=(g i).card := by
  have h := congrArg Finset.card (trim_map g i); simpa using h

theorem trim_mult (g : V → Finset E) (K : Finset V) (hK:K.Nonempty) :
    multiplicity (trim g) K = multiplicity g K := by
  have hs (e:live g) : support (trim g) e = support g (e:E) := by ext; simp [support,trim]
  have eq : (Finset.univ.filter (fun e:live g => support (trim g) e=K)).map
      (Function.Embedding.subtype _) = Finset.univ.filter (fun e:E => support g e=K) := by
    ext e; simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,
      Function.Embedding.subtype_apply,hs]
    constructor
    · rintro ⟨x,hx,rfl⟩; exact hx
    · intro h; obtain ⟨i,hi⟩ := hK
      rw [←h] at hi; have he := (Finset.mem_filter.mp hi).2
      exact ⟨⟨e,by simp [live]; exact ⟨i,he⟩⟩,h,rfl⟩
  simpa [multiplicity] using congrArg Finset.card eq

/-- Integrates away every ambient column unused by the graph. In particular
the padding ∅ in the parity construction is not counted as a real shock. -/
theorem read_trim (ν : Measure ARM05.MarginInterval) [IsProbabilityMeasure ν]
    (g : V → Finset E) (A : Finset V) (R : ℕ) : read ν g A R = read ν (trim g) A R := by
  let φ := fun (z:E→ARM05.MarginInterval) (e:live g) => z (e:E)
  let μ := Measure.pi (fun _ : E => ν)
  let μ' := Measure.pi (fun _ : live g => ν)
  have hp : MeasurePreserving φ μ μ' := project_iid (fun _ : E => ν) (live g)
  have eqY (z:E→ARM05.MarginInterval) (i:V) : graphY g z i = graphY (trim g) (φ z) i := by
    unfold graphY; rw [←trim_map g i]
    by_cases hn:(trim g i).Nonempty
    · simp only [Finset.map_nonempty,hn,dite_eq_left,Finset.inf'_map]; rfl
    · simp [Finset.map_nonempty,hn]
  have eqInt (f:(A→Fin R→Bool)→ℝ) :
      ∫ w,f w ∂read ν g A R = ∫ w,f w ∂read ν (trim g) A R := by
    unfold read; rw [physical_integral,physical_integral]
    let F := fun z : live g → ARM05.MarginInterval => ∫ w,f w ∂Measure.pi (fun i:A =>
      block R (erasureP (graphY (trim g) z i) (graphY_range (trim g) z i)))
    have hF : AEStronglyMeasurable F μ' := by
      let chan := channel R (fun (z:live g → ARM05.MarginInterval) (i:A) =>
        erasureP (graphY (trim g) z i) (graphY_range (trim g) z i))
        (measurable_erasure _ _ (fun i:A => graphY_meas (trim g) (i:V)))
      exact ((measurable_of_finite f).stronglyMeasurable.integral_kernel (κ:=chan)).aestronglyMeasurable
    change _ = ∫ z,F z ∂μ'
    have hh : ∫ z,F (φ z) ∂μ = ∫ z,F z ∂μ' := by
      rw [←hp.map_eq]; exact (integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hF)).symm
    rw [←hh]; apply integral_congr_ae; apply ae_of_all; intro z
    have pq (i:A) : erasureP (graphY g z i) (graphY_range g z i) =
        erasureP (graphY (trim g) (φ z) i) (graphY_range (trim g) (φ z) i) := by
      apply Subtype.ext; simp only [erasureP,eqY]
    change _ = ∫ w,f w ∂Measure.pi (fun i:A => block R (erasureP (graphY (trim g) (φ z) i) _))
    simp_rw [←pq]
  apply MeasureTheory.ext_iff_measureReal_singleton.mpr; intro w
  simpa only [integral_indicator_one (MeasurableSet.singleton w)] using eqInt (({w} : Set _).indicator 1)

#print axioms trim_live
#print axioms trim_mult
#print axioms read_trim
end
end ARM05.Cap
