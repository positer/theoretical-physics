import Readout
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace ARM05.Trade
noncomputable section
open Classical ARM05.Rect
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Signed tables are indexed by named supports, not by a list of unlabeled cells. -/
def avoid (f : Finset V → ℤ) (S : Finset V) :=
  ∑ K : Finset V, if Disjoint K S then f K else 0
def weight (f : Finset V → ℤ) := ∑ K : Finset V, |f K|

private def out (i : V) (f : Finset V → ℤ) (K : Finset V) := if i ∈ K then 0 else f K
private def inn (i : V) (f : Finset V → ℤ) (K : Finset V) := if i ∈ K then f K else 0

private theorem away (i : V) (f : Finset V → ℤ) (S : Finset V) :
    avoid (out i f) S = avoid f (insert i S) := by
  unfold avoid; apply Finset.sum_congr rfl; intro K _
  by_cases hi : i ∈ K <;> by_cases hs : Disjoint K S <;>
    simp [out,hi,hs,Finset.disjoint_insert_right]

private theorem avoid_split (i : V) (f : Finset V → ℤ) (S : Finset V) :
    avoid (out i f) S + avoid (inn i f) S = avoid f S := by
  unfold avoid; rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro K _
  by_cases hs : Disjoint K S <;> by_cases hi : i ∈ K <;> simp [out,inn,hs,hi]

private theorem weight_split (i : V) (f : Finset V → ℤ) :
    weight (out i f) + weight (inn i f) = weight f := by
  unfold weight; rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro K _
  by_cases hi : i ∈ K <;> simp [out,inn,hi]

private theorem two_slots (f : Finset V → ℤ) (hf : ∃ K, f K ≠ 0)
    (hz : avoid f ∅ = 0) : ∃ U W, U ≠ W ∧ f U ≠ 0 ∧ f W ≠ 0 := by
  obtain ⟨U,hU⟩ := hf
  by_contra! h
  have hz' : ∑ K : Finset V, f K = 0 := by simpa [avoid] using hz
  have hsingle : (∑ K : Finset V, f K) = f U := by
    apply Finset.sum_eq_single U
    · intro W _ hW; by_contra hNW
      exact hNW (h U W hW.symm hU)
    · simp
  exact hU (hsingle.symm.trans hz')

/-- Elementary form of the classical minimum nonzero integral trade volume:
if all avoidance marginals of order ≤t vanish, total variation in integer
units is at least 2^(t+1). Uses no prior about simple hyperedges. -/
theorem trade_weight (t : ℕ) (f : Finset V → ℤ) (hf : ∃ K, f K ≠ 0)
    (hz : ∀ S : Finset V, S.card ≤ t → avoid f S = 0) :
    (2:ℤ)^(t+1) ≤ weight f := by
  induction t generalizing f with
  | zero =>
    obtain ⟨U,W,hne,hu,hw⟩ := two_slots f hf (hz ∅ (by simp))
    have hw2 : (∑ K ∈ ({U,W} : Finset (Finset V)), |f K|) ≤ weight f :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun K _ _ => abs_nonneg _)
    simp [hne] at hw2
    have h1 := abs_pos.mpr hu; have h2 := abs_pos.mpr hw
    norm_num; omega
  | succ t ih =>
    obtain ⟨U,W,hne,hu,hw⟩ := two_slots f hf (hz ∅ (by simp))
    have split : ∃ i : V, ¬ (i ∈ U ↔ i ∈ W) := by
      by_contra! hh; exact hne (Finset.ext hh)
    obtain ⟨i,hi⟩ := split
    have ex : (∃ K, out i f K ≠ 0) ∧ (∃ K, inn i f K ≠ 0) := by
      by_cases h0 : i ∈ U
      · have h1 : i ∉ W := fun hh => hi ⟨fun _=>hh,fun _=>h0⟩
        exact ⟨⟨W,by simpa [out,h1] using hw⟩,⟨U,by simpa [inn,h0] using hu⟩⟩
      · have h1 : i ∈ W := by by_contra hh; exact hi ⟨fun h=>(h0 h).elim,fun h=>(hh h).elim⟩
        exact ⟨⟨U,by simpa [out,h0] using hu⟩,⟨W,by simpa [inn,h1] using hw⟩⟩
    have z0 (S : Finset V) (hS : S.card ≤ t) : avoid (out i f) S = 0 := by
      rw [away]; apply hz
      exact (Finset.card_insert_le _ _).trans (by omega)
    have z1 (S : Finset V) (hS : S.card ≤ t) : avoid (inn i f) S = 0 := by
      have h := avoid_split i f S; rw [z0 S hS,hz S (by omega)] at h; omega
    have L := ih (out i f) ex.1 z0
    have R := ih (inn i f) ex.2 z1
    have eq := weight_split i f
    rw [pow_succ]; omega

variable {E E' : Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
def link (g : V → Finset E) (i : V) (K : Finset V) : ℤ :=
  if i ∈ K then (multiplicity g K : ℤ) else 0
theorem link_nonneg (g : V → Finset E) (i : V) (K : Finset V) : 0 ≤ link g i K := by
  unfold link; split <;> positivity

theorem link_avoid (g : V → Finset E) (i : V) (S : Finset V) :
    avoid (link g i) S = ((touched g (insert i S)).card:ℤ) - ((touched g S).card:ℤ) := by
  let L := (univ : Finset (Finset V)).filter (fun K => i ∈ K ∧ Disjoint K S)
  have hgroup : (∑ K ∈ L, multiplicity g K) = (g i \ touched g S).card := by
    unfold multiplicity
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    congr 1
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and, L,Finset.mem_sdiff,Finset.disjoint_left,
      touched,Finset.mem_biUnion,support]
    constructor
    · rintro ⟨hi,hn⟩; refine ⟨hi,?_⟩
      rintro ⟨j,hj,he⟩; exact hn he hj
    · rintro ⟨hi,hn⟩; exact ⟨hi,fun j he hj => hn ⟨j,hj,he⟩⟩
  have he : avoid (link g i) S = ((∑ K ∈ L, multiplicity g K):ℕ) := by
    unfold avoid L; rw [Nat.cast_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl; intro K _
    by_cases hi : i ∈ K <;> by_cases hd : Disjoint K S <;> simp [link,hi,hd]
  rw [he,hgroup]
  have h := Finset.card_sdiff_add_card (g i) (touched g S)
  have hI : touched g (insert i S) = g i ∪ touched g S := by simp [touched]
  rw [hI]; omega

theorem link_total (g : V → Finset E) (i : V) : (∑ K, link g i K) = (g i).card := by
  simpa [avoid,touched] using link_avoid g i ∅

private theorem avoid_diff (f h : Finset V → ℤ) (S : Finset V) :
    avoid (fun K => f K - h K) S = avoid f S - avoid h S := by
  unfold avoid; rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro K _; by_cases hd : Disjoint K S <;> simp [hd]

/-- A discrepancy after all ≤t+1 named hit counts match forces a vertex of
combined degree ≥2^(t+1). This is the integral obstruction at a true graph link. -/
theorem link_obstruction (g : V → Finset E) (g' : V → Finset E') (t : ℕ)
    (same : ∀ S : Finset V, S.card ≤ t+1 → (touched g S).card = (touched g' S).card)
    (K : Finset V) (i : V) (hi : i ∈ K) (diff : multiplicity g K ≠ multiplicity g' K) :
    (2:ℤ)^(t+1) ≤ ((g i).card:ℤ) + ((g' i).card:ℤ) := by
  let f := fun T => link g i T - link g' i T
  have nonzero : ∃ T, f T ≠ 0 := ⟨K,by
    dsimp [f,link]; simp only [hi,ite_true]; exact sub_ne_zero.mpr (by exact_mod_cast diff)⟩
  have hzero (S : Finset V) (hs : S.card ≤ t) : avoid f S = 0 := by
    dsimp only [f]
    rw [avoid_diff,link_avoid,link_avoid,same S (by omega),
      same (insert i S) ((Finset.card_insert_le _ _).trans (by omega))]; ring
  refine (trade_weight t f nonzero hzero).trans ?_
  unfold weight
  calc
    _ ≤ ∑ T : Finset V, (link g i T + link g' i T) := Finset.sum_le_sum (fun T _ => by
          dsimp only [f]; rw [abs_le]; constructor <;> linarith [link_nonneg g i T,link_nonneg g' i T])
    _ = _ := by rw [Finset.sum_add_distrib,link_total,link_total]

theorem hard_budget_upper (g : V → Finset E) (g' : V → Finset E') (t D : ℕ) (small : D < 2^t)
    (dg : ∀ i, (g i).card ≤ D) (dg' : ∀ i, (g' i).card ≤ D)
    (same : ∀ S : Finset V, S.card ≤ t+1 → (touched g S).card = (touched g' S).card) :
    ∀ K : Finset V, K.Nonempty → multiplicity g K = multiplicity g' K := by
  intro K hK; obtain ⟨i,hi⟩ := hK; by_contra hd
  have h := link_obstruction g g' t same K i hi hd
  have hd1 : ((g i).card:ℤ) ≤ D := by exact_mod_cast dg i
  have hd2 : ((g' i).card:ℤ) ≤ D := by exact_mod_cast dg' i
  have hsm : (D:ℤ) < (2:ℤ)^t := by exact_mod_cast small
  rw [pow_succ] at h; omega

#print axioms trade_weight
#print axioms link_avoid
#print axioms link_total
#print axioms link_obstruction
#print axioms hard_budget_upper
end
end ARM05.Trade
