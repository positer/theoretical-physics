import CapUpper
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace ARM05.Cap
noncomputable section
open Classical ARM05.Physical ARM05.Rect ARM05.Trade
variable {V : Type*} [Fintype V] [DecidableEq V]
def rmin (V:Type*) [Fintype V] [DecidableEq V] (D:ℕ) (H:ℝ→ℝ) (a b:ℝ) : ℝ :=
  (Finset.univ : Finset (Finset V)).inf' Finset.univ_nonempty
    (fun A => gap (Fintype.card V) D H a b A / 2)
theorem rmin_pos (D:ℕ) (H:ℝ→ℝ) {a b:ℝ} (hab:a<b) (ha:0<H a) :
    0<rmin V D H a b := by
  unfold rmin; rw [Finset.lt_inf'_iff]; exact fun _ _ => half_pos (gap_pos D H hab ha _)
theorem rmin_le (D:ℕ) (H:ℝ→ℝ) (a b:ℝ) (A:Finset V) :
    rmin V D H a b≤gap (Fintype.card V) D H a b A / 2 :=
  Finset.inf'_le _ (Finset.mem_univ A)

abbrev Selected (V:Type*) [Fintype V] (B:ℕ) := {A:Finset V // A.card≤B}
def rfit {D B:ℕ} (g:Model V D) (ν : Measure ARM05.MarginInterval) (u:ℝ)
    (x:Selected V B → ℝ) := ∀ A:Selected V B, |x A - graphMoment ν g.inc A.1| < u

def output (D B:ℕ) (ν : Measure ARM05.MarginInterval) (u:ℝ) (x:Selected V B→ℝ) : Finset V→ℕ :=
  if h:∃ g:Model V D,rfit g ν u x then multiplicity h.choose.inc else fun _=>0

theorem cap_decoder {D:ℕ} (ν : Measure ARM05.MarginInterval) [IsProbabilityMeasure ν]
    (H : ℝ → ℝ) (cal : Calibration ν H) {a b:ℝ} (ha : a∈Ioo (0:ℝ) (1/2))
    (hb : b∈Ioo (0:ℝ) (1/2)) (hab:a<b) (t:ℕ) (hd:D<2^t) (g:Model V D) (x:Selected V (t+1)→ℝ)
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
  exact hard_budget_upper _ _ t D hd hex.choose.deg g.deg
    (restricted_unique _ _ _ D hex.choose.deg g.deg ν H cal ha hb hab xx
      (fit hex.choose hex.choose_spec) (fit g hf))

/-- A single flag per selected site on a fresh snapshot: the signed product
has deterministic square 4^{-|A|}, so its variance is at most 1. -/
theorem one_var (ν : Measure ARM05.MarginInterval) [IsProbabilityMeasure ν] {D:ℕ}
    (g:Model V D) (A:Finset V) : variance (@moment A _ 1) (read ν g.inc A 1) ≤ 1 := by
  unfold read; rw [moment_variance _ (by decide : 0<1)]
  have aux (x:ℝ) : x^2+(1/4-x^2)=1/4 := by ring
  simp only [Nat.cast_one,div_one,aux,Finset.prod_const,Finset.card_univ,integral_const,probReal_univ,one_smul]
  have hn := pow_le_one₀ (by norm_num : (0:ℝ)≤1/4) (by norm_num : (1/4:ℝ)≤1) (n:=Fintype.card A)
  nlinarith [sq_nonneg (∫ z,∏ i:A,graphY g.inc z i ∂Measure.pi (fun _ : Fin g.m => ν))]

/-- Observations from a genuine budget-feasible deterministic rotation; no
full-system snapshot is used. Each A gets N distinct independent shots. -/
theorem cap_sample_bound {D N:ℕ} (ν : Measure ARM05.MarginInterval) [IsProbabilityMeasure ν]
    (H : ℝ → ℝ) (cal : Calibration ν H) {a b:ℝ} (ha : a∈Ioo (0:ℝ) (1/2))
    (hb : b∈Ioo (0:ℝ) (1/2)) (hab:a<b) (t:ℕ) (hd:D<2^t) (g:Model V D) (hN:0<N) :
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
    apply cap_decoder ν H cal ha hb hab t hd g (stat w) _ K hK
    intro A; exact lt_of_not_ge (fun h => hh (Set.mem_iUnion.mpr ⟨A,h⟩))
  calc
    _ ≤ (Measure.pi P).real (⋃ A,bad A) := measureReal_mono inc
    _ ≤ ∑ A, (Measure.pi P).real (bad A) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Selected V (t+1), 1/(N:ℝ)/u^2 := Finset.sum_le_sum (fun A _ => tail A)
    _ = _ := by simp

#print axioms cap_decoder
#print axioms one_var
#print axioms cap_sample_bound
end
end ARM05.Cap
