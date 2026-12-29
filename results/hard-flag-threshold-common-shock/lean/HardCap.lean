import Coupling
import Parity
import Trim
import Power
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace ARM05.Cap
noncomputable section
open Classical ARM05.Physical ARM05.Rect ARM05.Parity
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The physically admissible graph class disallows empty true hyperedges;
parallel supported columns and sites with degree zero are allowed. -/
def Ident (ν : Measure ARM05.MarginInterval) (V : Type) [Fintype V] [DecidableEq V] (B D : ℕ) : Prop :=
  ∀ {E E' : Type} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
    (g : V→Finset E) (g' : V→Finset E'),
      (∀ e,∃ i,e∈g i) → (∀ e,∃ i,e∈g' i) →
      (∀ i,(g i).card≤D) → (∀ i,(g' i).card≤D) →
      (∀ A : Finset V,A.card≤B → read ν g A 1=read ν g' A 1) →
      ∀ K:Finset V,K.Nonempty → multiplicity g K=multiplicity g' K

theorem parity_laws (ν : Measure ARM05.MarginInterval) [IsProbabilityMeasure ν]
    (W A : Finset V) (hsize : A.card < W.card) (R : ℕ) :
    read ν (trim (graph W 0)) A R = read ν (trim (graph W 1)) A R := by
  have hn : ¬ W⊆A := fun h => (Finset.card_le_card h).not_gt hsize
  obtain ⟨j,hj,hna⟩ := Finset.not_subset.mp hn
  rw [←read_trim ν (graph W 0),←read_trim ν (graph W 1)]
  exact read_reindex ν _ _ A R (toggle j) (fun i hi => flip_inc hj hna i hi)

theorem hard_threshold (ν : Measure ARM05.MarginInterval) [IsProbabilityMeasure ν] (H : ℝ→ℝ)
    (cal : Calibration ν H) (t D : ℕ) (room : t+1 < Fintype.card V) :
    Ident ν V (t+1) D ↔ D<2^t := by
  constructor
  · intro hid; by_contra! hD
    obtain ⟨W,_,hw⟩ := Finset.exists_subset_card_eq
      (s:= (Finset.univ:Finset V)) (n:=t+2) (by simpa using (show t+2 ≤ Fintype.card V by omega))
    have nd : W.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i,hi⟩ := nd
    have degree (p : ℕ) (hp : p=0 ∨ p=1) (j:V) : ((trim (graph W p)) j).card≤D := by
      rw [trim_deg]
      rcases hp with rfl|rfl
      · rw [(degrees W t hw j).1]; split <;> omega
      · rw [(degrees W t hw j).2]; split <;> omega
    have he := hid (trim (graph W 0)) (trim (graph W 1)) (trim_live _) (trim_live _)
      (degree 0 (Or.inl rfl)) (degree 1 (Or.inr rfl))
      (fun A hA => parity_laws ν W A (by omega) 1) {i} (Finset.singleton_nonempty i)
    rw [trim_mult _ _ (Finset.singleton_nonempty i),trim_mult _ _ (Finset.singleton_nonempty i)] at he
    obtain ⟨h0,h1⟩ := distinct_supports hi
    exact h1 (he.symm.trans h0)
  · intro hD E E' _ _ _ _ g g' _ _ dg dg' same
    exact cap_upper ν H cal g g' t D hD dg dg' same

theorem all_sites (ν : Measure ARM05.MarginInterval) [IsProbabilityMeasure ν] (H : ℝ→ℝ)
    (cal : Calibration ν H) (B D : ℕ) (room : Fintype.card V ≤ B) : Ident ν V B D := by
  intro E E' _ _ _ _ g g' he he' _ _ same
  have hh (A : Finset V) := subset_law_identifies_hits ν H cal g g' B same A (A.card_le_univ.trans room)
  have tot := hh univ
  rw [hits_total g he,hits_total g' he'] at tot
  have eq : ∀ T,multiplicity g T=multiplicity g' T := by
    apply zeta_injective
    intro T; have e := hh Tᶜ; have hl := sum_add_hits g T; have hr := sum_add_hits g' T; omega
  exact fun K _ => eq K

#print axioms parity_laws
#print axioms hard_threshold
#print axioms all_sites
end
end ARM05.Cap
