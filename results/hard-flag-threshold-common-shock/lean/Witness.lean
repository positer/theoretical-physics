import Endpoint
import Represent
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace ARM05.Cap
noncomputable section
open Classical ARM05.Physical ARM05.Rect ARM05.Parity
variable {V:Type} [Fintype V] [DecidableEq V]

/-- One fixed *admissible* pair, simultaneously for every finite repeat
count. The hidden graph cannot be selected anew according to the protocol. -/
theorem bad_pair (ν:Measure ARM05.MarginInterval) [IsProbabilityMeasure ν] (t D:ℕ)
    (room:t+1<Fintype.card V) (large:2^t≤D) :
    ∃ g0 g1 : Model V D, (∃ i:V,multiplicity g0.inc {i}≠multiplicity g1.inc {i}) ∧
      ∀ (A:Finset V), A.card≤t+1 → ∀ R:ℕ,read ν g0.inc A R=read ν g1.inc A R := by
  obtain ⟨W,_,hw⟩ := Finset.exists_subset_card_eq (s:= (Finset.univ:Finset V)) (n:=t+2)
      (by simpa using (show t+2 ≤ Fintype.card V by omega))
  have nd : W.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i,hi⟩ := nd
  have dg (p:ℕ) (hp:p=0 ∨ p=1) (j:V) : (trim (graph W p) j).card≤D := by
    rw [trim_deg]; rcases hp with rfl|rfl
    · rw [(degrees W t hw j).1]; split <;> omega
    · rw [(degrees W t hw j).2]; split <;> omega
  obtain ⟨m,hm,hmr⟩ := model_rep (trim (graph W 0)) D (dg 0 (Or.inl rfl)) (trim_live _) ν
  obtain ⟨n,hn,hnr⟩ := model_rep (trim (graph W 1)) D (dg 1 (Or.inr rfl)) (trim_live _) ν
  refine ⟨m,n,⟨i,?_⟩,?_⟩
  · rw [hm,hn,trim_mult _ _ (Finset.singleton_nonempty i), trim_mult _ _ (Finset.singleton_nonempty i)]
    obtain ⟨h0,h1⟩ := distinct_supports hi; rw [h0]; exact Ne.symm h1
  · intro A hA R; rw [hmr,hnr]; exact parity_laws ν W A (by omega) R

/-- No estimator of even the one differing multiplicity can achieve maximal
error below 1/2 when the history distributions are identical. -/
theorem two_point_floor {O:Type*} [MeasurableSpace O] [MeasurableSingletonClass O]
    (P:Measure O) [IsProbabilityMeasure P] {a b:O} (h:a≠b) :
    1/2 ≤ max (P.real ({a}:Set O)ᶜ) (P.real ({b}:Set O)ᶜ) := by
  have hd : Disjoint ({a}:Set O) {b} := Set.disjoint_singleton_left.mpr h
  have hu := measureReal_union (μ:=P) hd (MeasurableSet.singleton b)
  have hle : P.real (({a}:Set O) ∪ {b}) ≤ 1 := measureReal_le_one
  rw [measureReal_compl (MeasurableSet.singleton a),measureReal_compl (MeasurableSet.singleton b),probReal_univ]
  rcases le_total (P.real {a}) (P.real {b}) with hh|hh
  · exact (show (1/2:ℝ)≤1-P.real {a} by linarith).trans (le_max_left _ _)
  · exact (show (1/2:ℝ)≤1-P.real {b} by linarith).trans (le_max_right _ _)

#print axioms bad_pair
#print axioms two_point_floor
end
end ARM05.Cap
