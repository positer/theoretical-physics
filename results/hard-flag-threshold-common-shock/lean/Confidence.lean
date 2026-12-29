import CapSamples
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace ARM05.Cap
noncomputable section
open Classical ARM05.Physical ARM05.Rect ARM05.Trade
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem cap_decoder_any {D:ℕ} (ν : Measure ARM05.MarginInterval) [IsProbabilityMeasure ν]
    (H : ℝ → ℝ) (cal : Calibration ν H) {a b:ℝ} (ha : a∈Ioo (0:ℝ) (1/2))
    (hb : b∈Ioo (0:ℝ) (1/2)) (hab:a<b) (t:ℕ) (hd:D<2^t ∨ Fintype.card V≤t+1) (g:Model V D) (x:Selected V (t+1)→ℝ)
    (hf : rfit g ν (rmin V D H a b) x) :
    ∀ K:Finset V,K.Nonempty → output D (t+1) ν (rmin V D H a b) x K = multiplicity g.inc K := by
  let u := rmin V D H a b
  have hex : ∃ g':Model V D,rfit g' ν u x := ⟨g,hf⟩
  unfold output; rw [dif_pos hex]
  let xx := fun A:Finset V => if h:A.card≤t+1 then x ⟨A,h⟩ else 0
  have fit (g':Model V D) (hh:rfit g' ν u x) (A:Finset V) (hA:A.card≤t+1) :
      |xx A - graphMoment ν g'.inc A| < gap (Fintype.card V) D H a b A/2 := by
    dsimp [xx]; rw [dif_pos hA]
    exact (hh ⟨A,hA⟩).trans_le (rmin_le _ _ _ _ _)
  have recov := restricted_unique _ _ (t+1) D hex.choose.deg g.deg ν H cal ha hb hab xx
    (fit hex.choose hex.choose_spec) (fit g hf)
  rcases hd with small | full
  · exact hard_budget_upper _ _ t D small hex.choose.deg g.deg recov
  · have hh (A : Finset V) := recov A (A.card_le_univ.trans full)
    have tot := hh univ
    rw [hits_total _ hex.choose.nonemptySupport,hits_total _ g.nonemptySupport] at tot
    have he : ∀ T,multiplicity hex.choose.inc T=multiplicity g.inc T := by
      apply zeta_injective; intro T
      have e := hh Tᶜ; have hl := sum_add_hits hex.choose.inc T
      have hr := sum_add_hits g.inc T; omega
    exact fun K _ => he K

/-- Observations from a genuine budget-feasible deterministic rotation; no
full-system snapshot is used. Each A gets N distinct independent shots. -/
theorem cap_sample_bound_any {D N:ℕ} (ν : Measure ARM05.MarginInterval) [IsProbabilityMeasure ν]
    (H : ℝ → ℝ) (cal : Calibration ν H) {a b:ℝ} (ha : a∈Ioo (0:ℝ) (1/2))
    (hb : b∈Ioo (0:ℝ) (1/2)) (hab:a<b) (t:ℕ) (hd:D<2^t ∨ Fintype.card V≤t+1) (g:Model V D) (hN:0<N) :
    let u := rmin V D H a b
    let session := fun A : Selected V (t+1) => Measure.pi (fun _ : Fin N => read ν g.inc A.1 1)
    let stat := fun (w : (A:Selected V (t+1))→Fin N→ A.1 → Fin 1 → Bool) (A:Selected V (t+1)) =>
      sampleMean moment (w A)
    (Measure.pi session).real {w | ∃ K:Finset V,K.Nonempty ∧ output D (t+1) ν u (stat w) K ≠ multiplicity g.inc K}
       ≤ Fintype.card (Selected V (t+1)) * (1/(N:ℝ)/u^2) := by
  intro u P stat
  have hu : 0<u := rmin_pos D H hab (cal.positive _ ha)
  let event (A : Selected V (t+1)) := {z : Fin N → A.1 → Fin 1 → Bool |
    u ≤ |sampleMean moment z - graphMoment ν g.inc A.1|}
  let bad (A : Selected V (t+1)) : Set ((T:Selected V (t+1))→Fin N→ T.1 → Fin 1 → Bool) := Function.eval A ⁻¹' event A
  letI pprob (A : Selected V (t+1)) : IsProbabilityMeasure (read ν g.inc A.1 1) := by unfold read; infer_instance
  letI pprod (A : Selected V (t+1)) : IsProbabilityMeasure (P A) := by dsimp [P]; infer_instance
  have tail (A : Selected V (t+1)) : (Measure.pi P).real (bad A) ≤ 1/(N:ℝ)/u^2 := by
    have hp := measurePreserving_eval P A
    have he : (Measure.pi P).real (bad A)=(P A).real (event A) := by
      change (Measure.pi P).real (Function.eval A ⁻¹' event A)=_
      rw [←map_measureReal_apply hp.measurable (Set.toFinite _).measurableSet,hp.map_eq]
    rw [he]
    let law := read ν g.inc A.1 1
    have hc := meas_ge_le_variance_div_sq
      (ARM05.Leaves.finite_mem2 (P A) (@sampleMean _ (@moment A.1 _ 1) N)) hu
    change Measure.pi (fun _:Fin N => law) _ ≤ _ at hc
    rw [mean_iid law _ hN,read_mean ν g.inc A.1 (by decide : 0<1),variance_iid law _ hN] at hc
    have hv := variance_nonneg (@moment A.1 _ 1) law
    calc (P A).real (event A) ≤ variance (@moment A.1 _ 1) law/N/u^2 :=
           (ENNReal.toReal_mono ENNReal.ofReal_ne_top hc).trans_eq (ENNReal.toReal_ofReal (by positivity))
         _ ≤ _ := by gcongr; exact one_var ν g A.1
  have inc : {w | ∃ K:Finset V,K.Nonempty ∧ output D (t+1) ν u (stat w) K ≠ multiplicity g.inc K}
      ⊆ ⋃ A, bad A := by
    rintro w ⟨K,hK,hn⟩; by_contra hh
    apply hn
    apply cap_decoder_any ν H cal ha hb hab t hd g (stat w) _ K hK
    intro A; exact lt_of_not_ge (fun h => hh (Set.mem_iUnion.mpr ⟨A,h⟩))
  calc
    _ ≤ (Measure.pi P).real (⋃ A,bad A) := measureReal_mono inc
    _ ≤ ∑ A, (Measure.pi P).real (bad A) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Selected V (t+1), 1/(N:ℝ)/u^2 := Finset.sum_le_sum (fun A _ => tail A)
    _ = _ := by simp

/-- A single sample budget independent of the true graph. -/
theorem exists_budget (K:ℕ) {u ε:ℝ} (hu:0<u) (he:0<ε) :
    ∃ N:ℕ, 0<N ∧ (K:ℝ)*(1/(N:ℝ)/u^2)<ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 ((K:ℝ)/(ε*u^2)))
  have hn : (0:ℝ)<N := (le_max_left _ _).trans_lt hN
  have hh := (div_lt_iff₀ (mul_pos he (sq_pos_of_pos hu))).mp ((le_max_right _ _).trans_lt hN)
  refine ⟨N, by exact_mod_cast hn, ?_⟩
  field_simp
  nlinarith

#print axioms cap_decoder_any
#print axioms cap_sample_bound_any
#print axioms exists_budget
end
end ARM05.Cap
