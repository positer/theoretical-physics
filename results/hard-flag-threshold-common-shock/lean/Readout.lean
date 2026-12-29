import UniformGap
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace ARM05.Rect
noncomputable section
open Classical ARM05.Physical ARM05.Slices

variable {V : Type*} [Fintype V] [DecidableEq V]
/-- Bound edge identities by nD: each physical edge has at least one endpoint.
All finite admissible tables admit such an enumeration; edge identity is not an output. -/
structure Model (V : Type*) [Fintype V] (D : ℕ) where
  m : Fin (Fintype.card V*D+1)
  inc : V → Finset (Fin m)
  deg : ∀ i, (inc i).card ≤ D
  nonemptySupport : ∀ e, ∃ i, e ∈ inc i

def gap (n D : ℕ) (H : ℝ → ℝ) (a b : ℝ) (A : Finset V) : ℝ :=
  (b-a)^A.card * (Real.exp (-((n:ℝ)*D*H b)) * H a)

theorem gap_pos (D : ℕ) (H : ℝ → ℝ) {a b : ℝ} (hab : a<b) (hH : 0<H a) (A : Finset V) :
    0 < gap (Fintype.card V) D H a b A := by
  unfold gap; exact mul_pos (pow_pos (sub_pos.mpr hab) _) (mul_pos (Real.exp_pos _) hH)

def fits {D : ℕ} (model : Model V D) (ν : Measure ARM05.MarginInterval)
    (H : ℝ → ℝ) (a b : ℝ) (x : Finset V → ℝ) :=
  ∀ A, |x A - graphMoment ν model.inc A| < gap (Fintype.card V) D H a b A/2

def recover (D : ℕ) (ν : Measure ARM05.MarginInterval) (H : ℝ → ℝ) (a b : ℝ)
    (x : Finset V → ℝ) : Finset V → ℕ :=
  if h : ∃ g : Model V D, fits g ν H a b x then multiplicity h.choose.inc else fun _ => 0

/-- Lower sets only, supports restricted to the measured cardinalities. -/
theorem restricted_unique {E E' : Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
    (g : V → Finset E) (g' : V → Finset E') (B D : ℕ)
    (dg : ∀ i, (g i).card ≤ D) (dg' : ∀ i, (g' i).card ≤ D)
    (ν : Measure ARM05.MarginInterval) [IsProbabilityMeasure ν] (H : ℝ → ℝ) (cal : Calibration ν H)
    {a b : ℝ} (h1 : a ∈ Ioo (0:ℝ) (1/2)) (h2 : b ∈ Ioo (0:ℝ) (1/2)) (hab : a < b)
    (x : Finset V → ℝ)
    (fit : ∀ A : Finset V, A.card ≤ B → |x A-graphMoment ν g A| < gap (Fintype.card V) D H a b A/2)
    (fit' : ∀ A : Finset V, A.card ≤ B → |x A-graphMoment ν g' A| < gap (Fintype.card V) D H a b A/2) :
    ∀ A : Finset V, A.card ≤ B → (touched g A).card = (touched g' A).card := by
  intro A; induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro hB
    have ih' : ∀ C : Finset V, C ⊂ A → (touched g C).card = (touched g' C).card :=
      fun C hc => ih C hc ((Finset.card_lt_card hc).le.trans hB)
    by_cases ha : A.Nonempty
    · have hf := abs_lt.mp (fit A hB)
      have hf' := abs_lt.mp (fit' A hB)
      rcases lt_trichotomy (touched g A).card (touched g' A).card with h|h|h
      · have hg := uniform_moment_gap g g' A ha ih' h D dg' ν H cal h1 h2 hab
        change gap (Fintype.card V) D H a b A ≤ _ at hg
        linarith [hf.1,hf'.2]
      · exact h
      · have hg := uniform_moment_gap g' g A ha (fun C hc => (ih' C hc).symm) h D dg ν H cal h1 h2 hab
        change gap (Fintype.card V) D H a b A ≤ _ at hg
        linarith [hf.2,hf'.1]
    · simp [Finset.not_nonempty_iff_eq_empty.mp ha,touched]

theorem recovery_correct {D : ℕ} (g : Model V D)
    (ν : Measure ARM05.MarginInterval) [IsProbabilityMeasure ν] (H : ℝ → ℝ) (cal : Calibration ν H)
    {a b : ℝ} (h1 : a ∈ Ioo (0:ℝ) (1/2)) (h2 : b ∈ Ioo (0:ℝ) (1/2)) (hab : a < b)
    (x : Finset V → ℝ) (hf : fits g ν H a b x) :
    recover D ν H a b x = multiplicity g.inc := by
  unfold recover
  have hex : ∃ g' : Model V D, fits g' ν H a b x := ⟨g,hf⟩
  rw [dif_pos hex]
  have hh (A : Finset V) := restricted_unique hex.choose.inc g.inc (Fintype.card V) D
    hex.choose.deg g.deg ν H cal h1 h2 hab x (fun T _ => hex.choose_spec T) (fun T _ => hf T) A (card_le_univ A)
  have htot := hh univ
  rw [hits_total _ hex.choose.nonemptySupport,hits_total _ g.nonemptySupport] at htot
  funext T
  apply zeta_injective _ _ _ T
  intro S; have hx := hh Sᶜ
  have hL := sum_add_hits hex.choose.inc S
  have hR := sum_add_hits g.inc S
  omega

def submedian {R N k : ℕ} (w : Fin (2*k+1) → Fin N → V → Fin R → Bool) (A : Finset V) : ℝ :=
  middle (fun j => sampleMean (subscore A) (w j))

/-- No second latent draw per subset: every estimated moment is read from the
same collection of conditional-erasure words, with fresh shocks between shots. -/
theorem full_physical_error {D R N : ℕ} (g : Model V D)
    (ν : Measure ARM05.MarginInterval) [IsProbabilityMeasure ν] (H : ℝ → ℝ) (cal : Calibration ν H)
    {a b : ℝ} (h1 : a ∈ Ioo (0:ℝ) (1/2)) (h2 : b ∈ Ioo (0:ℝ) (1/2)) (hab : a < b)
    (hR : 0<R) (hN : 0<N) (k : ℕ)
    (budget : ∀ A : Finset V, noise2 (Measure.pi (fun _ : Fin g.m => ν)) R (graphY g.inc) A / N /
       (gap (Fintype.card V) D H a b A/2)^2 ≤ 1/8) :
    let P := observed (Measure.pi (fun _ : Fin g.m => ν)) R (graphY g.inc) (graphY_range g.inc) (graphY_meas g.inc)
    (Measure.pi (fun _ : Fin (2*k+1) => Measure.pi (fun _ : Fin N => P))).real
      {w | recover D ν H a b (submedian w) ≠ multiplicity g.inc} ≤
          (2:ℝ)^(Fintype.card V) * Real.exp (-9*((2*k+1:ℕ):ℝ)/32) := by
  intro P
  let Pn := Measure.pi (fun _ : Fin N => P)
  let Pk := Measure.pi (fun _ : Fin (2*k+1) => Pn)
  let u (A : Finset V) := gap (Fintype.card V) D H a b A/2
  let bad (A : Finset V) := {w : Fin (2*k+1) → Fin N → V → Fin R → Bool |
    u A ≤ |submedian w A - graphMoment ν g.inc A|}
  have tail (A : Finset V) : Pk.real (bad A) ≤ Real.exp (-9*((2*k+1:ℕ):ℝ)/32) := by
    have hp := sub_block_error (Measure.pi (fun _ : Fin g.m => ν)) hR (graphY g.inc)
      (graphY_range g.inc) (graphY_meas g.inc) A hN (u A) (half_pos (gap_pos D H hab (cal.positive _ h1) A))
    apply middle_risk Pn (sampleMean (subscore A)) (graphMoment ν g.inc A) (u A) k
    · exact (Set.toFinite _).measurableSet
    · exact hp.trans (budget A)
  have hs : {w | recover D ν H a b (submedian w) ≠ multiplicity g.inc} ⊆ ⋃ A, bad A := by
    intro w hw; by_contra h
    apply hw
    apply recovery_correct g ν H cal h1 h2 hab
    intro A
    have hn : w ∉ bad A := fun hx => h (Set.mem_iUnion.mpr ⟨A,hx⟩)
    exact lt_of_not_ge hn
  calc
    _ ≤ Pk.real (⋃ A, bad A) := measureReal_mono hs
    _ ≤ ∑ A : Finset V, Pk.real (bad A) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _A : Finset V, Real.exp (-9*((2*k+1:ℕ):ℝ)/32) := Finset.sum_le_sum (fun A _ => tail A)
    _ = _ := by simp [Fintype.card_finset]

#print axioms gap_pos
#print axioms restricted_unique
#print axioms recovery_correct
#print axioms full_physical_error
end
end ARM05.Rect
