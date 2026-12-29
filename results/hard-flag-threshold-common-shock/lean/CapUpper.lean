import Trade
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace ARM05.Cap
noncomputable section
open Classical ARM05.Physical ARM05.Rect ARM05.Trade
variable {V E E' : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype E'] [DecidableEq E']

/-- Actually query *only* the named vertices in A, with R conditional Bernoulli flags at each. -/
def read (ν : Measure ARM05.MarginInterval) (g : V → Finset E) (A : Finset V) (R : ℕ) :=
  observed (Measure.pi (fun _ : E => ν)) R (fun z (i : A) => graphY g z i)
    (fun z i => graphY_range g z i) (fun i => graphY_meas g i)

theorem read_mean (ν : Measure ARM05.MarginInterval) [IsProbabilityMeasure ν] (g : V → Finset E)
    (A : Finset V) {R : ℕ} (hR : 0<R) :
    ∫ w, moment w ∂read ν g A R = graphMoment ν g A := by
  unfold read graphMoment target
  rw [moment_mean _ hR]; apply integral_congr_ae; apply ae_of_all; intro z
  exact Finset.prod_coe_sort A (graphY g z)

theorem subset_law_identifies_hits (ν : Measure ARM05.MarginInterval) [IsProbabilityMeasure ν]
    (H : ℝ → ℝ) (cal : Calibration ν H) (g : V → Finset E) (g' : V → Finset E')
    (B : ℕ) (same : ∀ A : Finset V, A.card ≤ B → read ν g A 1 = read ν g' A 1) :
    ∀ A : Finset V, A.card ≤ B → (touched g A).card = (touched g' A).card := by
  intro A; induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro hb
    have em : graphMoment ν g A = graphMoment ν g' A := by
      rw [←read_mean ν g A (by decide : 0<1),same A hb,read_mean ν g' A (by decide : 0<1)]
    have lower : ∀ C : Finset V, C ⊂ A → (touched g C).card = (touched g' C).card :=
      fun C hc => ih C hc ((Finset.card_lt_card hc).le.trans hb)
    by_cases ha : A.Nonempty
    · rcases lt_trichotomy (touched g A).card (touched g' A).card with h|h|h
      · exact False.elim ((moment_order g g' A ha lower h ν H cal).ne em.symm)
      · exact h
      · exact False.elim ((moment_order g' g A ha (fun C hc => (lower C hc).symm) h ν H cal).ne em)
    · simp [Finset.not_nonempty_iff_eq_empty.mp ha,touched]

/-- Hard B=t+1 flag budget: rotating subsets with exactly one flag per selected
label separates the whole class if max degree D is strictly below 2^t. -/
theorem cap_upper (ν : Measure ARM05.MarginInterval) [IsProbabilityMeasure ν]
    (H : ℝ → ℝ) (cal : Calibration ν H) (g : V → Finset E) (g' : V → Finset E')
    (t D : ℕ) (small : D<2^t) (dg : ∀ i,(g i).card ≤ D) (dg' : ∀ i,(g' i).card ≤ D)
    (same : ∀ A : Finset V, A.card ≤ t+1 → read ν g A 1 = read ν g' A 1) :
    ∀ K : Finset V, K.Nonempty → multiplicity g K = multiplicity g' K :=
  hard_budget_upper g g' t D small dg dg' (subset_law_identifies_hits ν H cal g g' (t+1) same)

#print axioms read_mean
#print axioms subset_law_identifies_hits
#print axioms cap_upper
end
end ARM05.Cap
