import Threshold
open Finset Set MeasureTheory
namespace ARM05
noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
def support (inc : V → Finset E) (e : E) : Finset V := Finset.univ.filter fun i => e ∈ inc i
def multiplicity (inc : V → Finset E) (T : Finset V) : ℕ :=
  (Finset.univ.filter fun e => support inc e = T).card

theorem sum_add_hits (inc : V → Finset E) (T : Finset V) :
    (∑ B ∈ T.powerset, multiplicity inc B) + (touched inc Tᶜ).card = Fintype.card E := by
  classical
  simp only [multiplicity, Finset.sum_card_fiberwise_eq_card_filter,Finset.mem_powerset]
  have hf : touched inc Tᶜ =
      Finset.univ.filter fun e : E => ¬ support inc e ⊆ T := by
    ext e
    simp only [touched, Finset.mem_biUnion, Finset.mem_compl, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.subset_iff, support]
    push Not
    constructor
    · intro ⟨i, hni, hi⟩; exact ⟨i, hi, hni⟩
    · intro ⟨i, hi, hni⟩; exact ⟨i, hni, hi⟩
  rw [hf, Finset.card_filter_add_card_filter_not]
  rfl

omit [DecidableEq V] in
theorem hits_total (inc : V → Finset E) (h : ∀ e, ∃ i, e ∈ inc i) :
    (touched inc Finset.univ).card = Fintype.card E := by
  suffices heq : touched inc Finset.univ = Finset.univ by rw [heq, Finset.card_univ]
  ext e; simp [touched, h]

omit [Fintype V] in
theorem zeta_injective (f g : Finset V → ℕ)
    (h : ∀ T : Finset V, (∑ B ∈ T.powerset, f B) = ∑ B ∈ T.powerset, g B) :
    ∀ T, f T = g T := by
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    have hx := h T
    have hm : T ∈ T.powerset := Finset.mem_powerset.mpr (by rfl)
    have hf := Finset.sum_erase_add _ f hm
    have hg := Finset.sum_erase_add _ g hm
    have hp : (∑ B ∈ T.powerset.erase T, f B) = ∑ B ∈ T.powerset.erase T, g B := by
      apply Finset.sum_congr rfl
      intro B hB
      have ⟨hne, hsub⟩ := Finset.mem_erase.mp hB
      exact ih B (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hsub,hne⟩)
    omega

/-- Equal observable probabilities for labelled site subsets force equal multiplicities.
    No equality of the edge-index types, no observed edge names, no simple-graph assumption. -/
theorem identify_actual_topology {E' : Type*} [Fintype E'] [DecidableEq E']
    (inc : V → Finset E) (hc : ∀ i, (inc i).Nonempty) (hne : ∀ e, ∃ i, e ∈ inc i)
    (inc' : V → Finset E') (hc' : ∀ i, (inc' i).Nonempty) (hne' : ∀ e, ∃ i, e ∈ inc' i)
    (t : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (h0 : 0 < (μ (Set.Ioi t)).toReal)
    (h1 : (μ (Set.Ioi t)).toReal < 1)
    (heq : ∀ A, Measure.pi (fun _ : E => μ) (good inc hc A (fun _ => t)) =
      Measure.pi (fun _ : E' => μ) (good inc' hc' A (fun _ => t))) :
    ∀ T, multiplicity inc T = multiplicity inc' T := by
  have he (A : Finset V) := recover_count inc hc inc' hc' A t μ h0 h1 (heq A)
  have hn := he Finset.univ
  rw [hits_total inc hne, hits_total inc' hne'] at hn
  apply zeta_injective
  intro T
  have h := he Tᶜ
  have hl := sum_add_hits inc T
  have hr := sum_add_hits inc' T
  omega

#print axioms sum_add_hits
#print axioms hits_total
#print axioms zeta_injective
#print axioms identify_actual_topology
end
end ARM05

