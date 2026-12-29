import Rectangles
import Inverse
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace ARM05.Rect
noncomputable section
open Classical ARM05.Physical ARM05.Slices
variable {V E E' : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype E'] [DecidableEq E']

/-- Common calibration required only in the open physical range of cutoffs.
No density for the joint law of site minima is assumed. -/
structure Calibration (ν : Measure ARM05.MarginInterval) (H : ℝ → ℝ) : Prop where
  positive : ∀ x ∈ Ioo (0:ℝ) (1/2), 0 < H x
  monotone : MonotoneOn H (Ioo (0:ℝ) (1/2))
  tail : ∀ x ∈ Ioo (0:ℝ) (1/2), ν.real {z : ARM05.MarginInterval | x < (z:ℝ)} = Real.exp (-H x)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem graph_above_iff (inc : V → Finset E) (z : E → ARM05.MarginInterval)
    (i : V) (x : ℝ) (hx : x < 1/2) : x < graphY inc z i ↔ ∀ e ∈ inc i, x < (z e : ℝ) := by
  by_cases hh : (inc i).Nonempty
  · simp only [graphY,dif_pos hh,Finset.lt_inf'_iff]
  · have he := Finset.not_nonempty_iff_eq_empty.mp hh
    simp [graphY,he]; simpa only [one_div] using hx

private def cap (inc : V → Finset E) (A : Finset V) (t : V → ℝ) (e : E) :=
  {x : ARM05.MarginInterval | ∀ i ∈ A, e ∈ inc i → t i < (x:ℝ)}

theorem single_cap (inc : V → Finset E) (A : Finset V) (t : V → ℝ)
    (ht : ∀ i ∈ A, t i ∈ Ioo (0:ℝ) (1/2)) (e : E)
    (ν : Measure ARM05.MarginInterval) [IsProbabilityMeasure ν] (H : ℝ → ℝ) (hH : Calibration ν H) :
    ν.real (cap inc A t e) = Real.exp (-edgePeak inc A (H ∘ t) e) := by
  let S := A.filter (fun i => e ∈ inc i)
  by_cases hS : S.Nonempty
  · obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S t hS
    have hja := (Finset.mem_filter.mp hj).1
    have hje := (Finset.mem_filter.mp hj).2
    have ceq : cap inc A t e = {x : ARM05.MarginInterval | t j < (x:ℝ)} := by
      ext x
      constructor
      · exact fun hx => hx j hja hje
      · exact fun hx i hai hei => (hmax i (Finset.mem_filter.mpr ⟨hai,hei⟩)).trans_lt hx
    have peq : edgePeak inc A (H ∘ t) e = H (t j) := by
      unfold edgePeak
      apply le_antisymm
      · apply Finset.max'_le
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact (hH.positive _ (ht j hja)).le
        · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
          exact hH.monotone (ht i (Finset.mem_filter.mp hi).1) (ht j hja) (hmax i hi)
      · apply Finset.le_max'
        apply Finset.mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨j,hj,rfl⟩
    rw [ceq,peq,hH.tail _ (ht j hja)]
  · have he := Finset.not_nonempty_iff_eq_empty.mp hS
    have ceq : cap inc A t e = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x i hi hei
      exact (hS ⟨i,Finset.mem_filter.mpr ⟨hi,hei⟩⟩).elim
    have peq : edgePeak inc A (H ∘ t) e = 0 := by
      unfold edgePeak
      change (insert 0 (S.image _)).max' _ = _
      simp [he]
    simp [ceq,peq]

theorem genuine_survival (inc : V → Finset E) (A : Finset V) (t : V → ℝ)
    (ht : ∀ i ∈ A, t i ∈ Ioo (0:ℝ) (1/2))
    (ν : Measure ARM05.MarginInterval) [IsProbabilityMeasure ν] (H : ℝ → ℝ) (hH : Calibration ν H) :
    surv (Measure.pi (fun _ : E => ν)) A (graphY inc) t = Real.exp (-exponent inc A (H ∘ t)) := by
  have he : above A (graphY inc) t = (Set.univ : Set E).pi (cap inc A t) := by
    ext z
    simp only [above, Set.mem_ofPred_eq,Set.mem_pi,Set.mem_univ,forall_true_left]
    constructor
    · intro hz e i hi hei
      exact (graph_above_iff inc z i _ (ht i hi).2).mp (hz i hi) e hei
    · intro hz i hi
      apply (graph_above_iff inc z i _ (ht i hi).2).mpr
      exact fun e hei => hz e i hi hei
  unfold surv; rw [measureReal_def,he,Measure.pi_pi,ENNReal.toReal_prod]
  calc
    _ = ∏ e, Real.exp (-edgePeak inc A (H ∘ t) e) :=
      Finset.prod_congr rfl (fun e _ => single_cap inc A t ht e ν H hH)
    _ = _ := by rw [←Real.exp_sum]; simp [exponent]

abbrev graphMoment (ν : Measure ARM05.MarginInterval) (g : V → Finset E) (A : Finset V) :=
  target (Measure.pi (fun _ : E => ν)) (graphY g) A

theorem moment_order (g : V → Finset E) (g' : V → Finset E') (A : Finset V) (ha : A.Nonempty)
    (proper : ∀ B : Finset V, B ⊂ A → (touched g B).card = (touched g' B).card)
    (top : (touched g A).card < (touched g' A).card)
    (ν : Measure ARM05.MarginInterval) [IsProbabilityMeasure ν] (H : ℝ → ℝ) (cal : Calibration ν H) :
    graphMoment ν g' A < graphMoment ν g A := by
  let κ := Measure.pi (fun _ : V => cut)
  let p := surv (Measure.pi (fun _ : E => ν)) A (graphY g)
  let q := surv (Measure.pi (fun _ : E' => ν)) A (graphY g')
  have hlt : ∀ᵐ t ∂κ, q t < p t := by
    filter_upwards [cut_ae (V:=V)] with t ht
    have hit : ∀ i ∈ A, t i ∈ Ioo (0:ℝ) (1/2) := fun i _ => ht i
    dsimp only [q,p]; rw [genuine_survival _ _ t hit ν H cal, genuine_survival _ _ t hit ν H cal]
    apply Real.exp_lt_exp.mpr
    have he := triangular g g' A ha (H ∘ t) (fun i _ => (cal.positive _ (ht i)).le) proper
    have hp : 0 < A.inf' ha (H ∘ t) := by
      rw [Finset.lt_inf'_iff]; exact fun i _ => cal.positive _ (ht i)
    have ht' : ((touched g A).card:ℝ) < ((touched g' A).card:ℝ) := by exact_mod_cast top
    nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr ht') hp]
  have qi : Integrable q κ := surv_L1 _ _ _ (graphY_meas g')
  have pi : Integrable p κ := surv_L1 _ _ _ (graphY_meas g)
  have ltint : (∫ t, q t ∂κ) < ∫ t, p t ∂κ := by
    refine lt_of_le_of_ne (integral_mono_ae qi pi (hlt.mono (fun _ h => h.le))) ?_
    intro eq
    have he := (integral_eq_iff_of_ae_le qi pi (hlt.mono (fun _ h => h.le))).mp eq
    obtain ⟨x,hx,hy⟩ := (hlt.and he).exists
    exact hx.ne hy
  change (∫ t, surv _ A _ t ∂Measure.pi (fun _ : V => cut)) < ∫ t, surv _ A _ t ∂Measure.pi (fun _ : V => cut) at ltint
  rw [layercake_moment _ _ _ (graphY_range g') (graphY_meas g'),
      layercake_moment _ _ _ (graphY_range g) (graphY_meas g)] at ltint
  exact lt_of_mul_lt_mul_left ltint (by positivity)

/-- The physical joint product moments identify all hit counts by a true subset induction. -/
theorem moments_determine_hits (g : V → Finset E) (g' : V → Finset E')
    (ν : Measure ARM05.MarginInterval) [IsProbabilityMeasure ν] (H : ℝ → ℝ) (cal : Calibration ν H)
    (eq : ∀ A, graphMoment ν g A = graphMoment ν g' A) :
    ∀ A : Finset V, (touched g A).card = (touched g' A).card := by
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ha : A.Nonempty
    · rcases lt_trichotomy (touched g A).card (touched g' A).card with h|h|h
      · exact False.elim ((moment_order g g' A ha ih h ν H cal).ne (eq A).symm)
      · exact h
      · exact False.elim ((moment_order g' g A ha (fun B hB => (ih B hB).symm) h ν H cal).ne (eq A))
    · simp [Finset.not_nonempty_iff_eq_empty.mp ha, touched]

/-- One finite word law, including R=1; identifiability is of labeled supports
and their multiplicities, not the identity of indistinguishable parallel edges. -/
theorem physical_identifies (g : V → Finset E) (g' : V → Finset E') (hn : ∀ e, ∃ i, e ∈ g i)
    (hn' : ∀ e, ∃ i, e ∈ g' i) (ν : Measure ARM05.MarginInterval) [IsProbabilityMeasure ν]
    (H : ℝ → ℝ) (cal : Calibration ν H) {R : ℕ} (hR : 0<R)
    (same : observed (Measure.pi (fun _ : E => ν)) R (graphY g) (graphY_range g) (graphY_meas g) =
      observed (Measure.pi (fun _ : E' => ν)) R (graphY g') (graphY_range g') (graphY_meas g')) :
    ∀ T, multiplicity g T = multiplicity g' T := by
  have em (A : Finset V) : graphMoment ν g A = graphMoment ν g' A := by
    rw [graphMoment, graphMoment,←sub_mean _ hR _ (graphY_range g) (graphY_meas g) A,
      same,sub_mean _ hR _ (graphY_range g') (graphY_meas g') A]
  have ec := moments_determine_hits g g' ν H cal em
  have tot := ec univ
  rw [hits_total g hn, hits_total g' hn'] at tot
  apply zeta_injective
  intro T
  have eq := ec Tᶜ
  have hl := sum_add_hits g T
  have hr := sum_add_hits g' T
  omega

#print axioms graph_above_iff
#print axioms single_cap
#print axioms genuine_survival
#print axioms moment_order
#print axioms moments_determine_hits
#print axioms physical_identifies
end
end ARM05.Rect
