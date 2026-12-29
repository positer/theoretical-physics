import CapUpper
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace ARM05.Parity
noncomputable section
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def flip (j : V) (T : Finset V) := if j∈T then T.erase j else insert j T
theorem flip_flip (j : V) (T : Finset V) : flip j (flip j T)=T := by
  by_cases h : j∈T <;> simp [flip,h]
def toggle (j : V) : Finset V ≃ Finset V := ⟨flip j,flip j,flip_flip j,flip_flip j⟩

theorem flip_parity (j : V) (T : Finset V) :
    (flip j T).card % 2 = 1 - T.card % 2 := by
  by_cases h : j∈T
  · simp only [flip,h,if_true]; have := Finset.card_erase_add_one h; omega
  · simp only [flip,h,if_false,Finset.card_insert_of_notMem h]; omega

theorem mem_flip {i j : V} (ne : i≠j) (T : Finset V) : i∈flip j T ↔ i∈T := by
  by_cases h : j∈T <;> simp [flip,h,ne]
theorem flip_sub {j : V} {W : Finset V} (hj : j∈W) (T : Finset V) :
    flip j T ⊆ W ↔ T ⊆ W := by
  have aux (Q : Finset V) (h : Q⊆W) : flip j Q⊆W := by
    by_cases hin : j∈Q
    · simp only [flip,hin,if_true]; exact (Finset.erase_subset _ _).trans h
    · simp [flip,hin,Finset.insert_subset_iff,hj,h]
  exact ⟨fun h => flip_flip j T ▸ aux _ h, aux T⟩

/-- Both parity populations on active W use a common padded independent-noise
tape. Columns with no incident site are integrated out; they are not supports. -/
def graph (W : Finset V) (p : ℕ) (i : V) : Finset (Finset V) :=
  W.powerset.filter fun T => i∈T ∧ T.card%2=p

theorem graph_mem (W T : Finset V) (p : ℕ) (i : V) :
    T∈graph W p i ↔ T ⊆ W ∧ i∈T ∧ T.card%2=p := by simp [graph]

theorem flip_inc {W A : Finset V} {j : V} (hj : j∈W) (hn : j∉A) (i : V) (hi : i∈A) :
    (graph W 0 i).map (toggle j).toEmbedding = graph W 1 i := by
  ext T
  have ne : i≠j := fun h => hn (h ▸ hi)
  have hm : T∈(graph W 0 i).map (toggle j).toEmbedding ↔ flip j T∈graph W 0 i := by
    simp only [Finset.mem_map]
    constructor
    · rintro ⟨Q,hq,eq⟩; change flip j Q=T at eq; rw [←eq,flip_flip]; exact hq
    · intro hh; exact ⟨flip j T,hh,flip_flip j T⟩
  rw [hm,graph_mem,graph_mem,flip_sub hj,mem_flip ne,flip_parity]
  constructor <;> rintro ⟨a,b,h⟩ <;> exact ⟨a,b,by omega⟩

theorem support_graph (W T : Finset V) (p : ℕ) :
    support (graph W p) T = if T⊆W ∧ T.card%2=p then T else ∅ := by
  ext i; by_cases h : T⊆W ∧ T.card%2=p <;> simp [support,h,graph_mem] <;> tauto

theorem distinct_supports {W : Finset V} {i : V} (hi : i∈W) :
    multiplicity (graph W 0) {i} = 0 ∧ multiplicity (graph W 1) {i} ≠ 0 := by
  constructor
  · simp only [multiplicity,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    intro T _; rw [support_graph]; split
    · rintro rfl; simp_all
    · simp
  · apply Nat.ne_of_gt; apply Finset.card_pos.mpr
    refine ⟨{i},?_⟩; simp [support_graph,hi]

private theorem total_degree {W : Finset V} {i : V} (hi:i∈W) :
    (graph W 0 i).card + (graph W 1 i).card = 2^(W.erase i).card := by
  let S := W.powerset.filter (fun T => i∈T)
  have hsplit : (graph W 0 i).card + (graph W 1 i).card = S.card := by
    have h0 : graph W 0 i = S.filter (fun T => T.card%2=0) := by ext; simp [S,graph,and_assoc]
    have h1 : graph W 1 i = S.filter (fun T => ¬T.card%2=0) := by
      ext T; simp only [S,graph,Finset.mem_filter,Finset.mem_powerset]; constructor
      · rintro ⟨a,b,h⟩; exact ⟨⟨a,b⟩,by omega⟩
      · rintro ⟨⟨a,b⟩,h⟩; exact ⟨a,b,by omega⟩
    rw [h0,h1,Finset.card_filter_add_card_filter_not]
  rw [hsplit,←Finset.card_powerset]
  apply Finset.card_bij' (fun T _ => T.erase i) (fun Q _ => insert i Q)
  · intro T hT; exact Finset.insert_erase (Finset.mem_filter.mp hT).2
  · intro Q hQ
    have hn : i∉Q := fun hm => Finset.notMem_erase i W ((Finset.mem_powerset.mp hQ) hm)
    simp [hn]
  · intro T hT; simp only [S,Finset.mem_filter,Finset.mem_powerset] at hT
    exact Finset.mem_powerset.mpr (Finset.erase_subset_erase i hT.1)
  · intro Q hQ; simp only [S,Finset.mem_filter,Finset.mem_powerset] at *
    exact ⟨Finset.insert_subset hi (hQ.trans (Finset.erase_subset _ _)),Finset.mem_insert_self _ _⟩

/-- The physical number of incident active shocks equals 2^t everywhere on
a B+1=t+2 block, with genuine degree zero at all other vertices. -/
theorem degrees (W : Finset V) (t : ℕ) (hc : W.card=t+2) (i : V) :
    (graph W 0 i).card = (if i∈W then 2^t else 0) ∧
    (graph W 1 i).card = (if i∈W then 2^t else 0) := by
  by_cases hi : i∈W
  · simp only [hi,if_true]
    have hh := Finset.card_erase_add_one hi
    have hne : (W.erase i).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j,hj⟩ := hne
    obtain ⟨hn,hw⟩ := Finset.mem_erase.mp hj
    have he := flip_inc (A:={i}) hw (by simpa using hn) i (by simp)
    have heq := congrArg Finset.card he
    simp only [Finset.card_map] at heq
    have htot := total_degree hi
    rw [show (W.erase i).card=t+1 by omega,pow_succ] at htot
    omega
  · have he (p:ℕ) : graph W p i=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro T hT; have h := (graph_mem W T p i).mp hT; exact hi (h.1 h.2.1)
    simp [hi,he]

#print axioms flip_inc
#print axioms support_graph
#print axioms distinct_supports
#print axioms degrees
end
end ARM05.Parity
