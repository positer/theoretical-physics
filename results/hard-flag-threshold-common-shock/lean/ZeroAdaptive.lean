import Operational
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace ARM05.Cap
noncomputable section
open Classical ARM05.Rect

variable {V : Type} [Fintype V] [DecidableEq V] {R : ℕ}
local instance : MeasurableSpace (List Bool) := ⊤
local instance : MeasurableSpace (List (List Bool)) := ⊤

private theorem empty_word_all (ν:Measure ARM05.MarginInterval) [IsProbabilityMeasure ν]
    {E E' : Type} [Fintype E] [Fintype E'] [DecidableEq E] [DecidableEq E']
    (g:V→Finset E) (g':V→Finset E') (R:ℕ) :
    read ν g ∅ R=read ν g' ∅ R := by
  apply Measure.ext_of_singleton; intro w
  have he : ({w} : Set ((∅:Finset V) → Fin R → Bool))=Set.univ := by
    apply Set.eq_univ_of_forall; intro x; apply Set.mem_singleton_iff.mpr; funext i; exact (Finset.notMem_empty (i:V) i.property).elim
  rw [he,measure_univ,measure_univ]


/-- At zero budget, two genuinely admissible models already suffice. -/
theorem zero_pair (ν:Measure ARM05.MarginInterval) [IsProbabilityMeasure ν] (D:ℕ) (hd:0<D) (i:V) :
    ∃ m n:Model V D, multiplicity m.inc {i}≠multiplicity n.inc {i} ∧
      ∀ A:Finset V,A.card≤0 → ∀ R:ℕ,read ν m.inc A R=read ν n.inc A R := by
  let g:V→Finset (Fin 0) := fun _=>∅
  let g':V→Finset Unit := fun j=>if j=i then {()} else ∅
  obtain ⟨m,hm,mr⟩:=model_rep g D (fun _=>by simp[g]) (fun e=>Fin.elim0 e) ν
  obtain ⟨n,hn,nr⟩:=model_rep g' D (fun j=>by dsimp[g'];split <;> simp <;> omega)
    (fun _=>⟨i,by simp[g']⟩) ν
  refine ⟨m,n,?_,?_⟩
  · have hs : support g' () = {i} := by ext j;by_cases hj:j=i <;> simp[support,g',hj]
    rw [hm,hn];simp [multiplicity,g,hs]
  · intro A hA R;have he:A=∅:=Finset.card_eq_zero.mp (by omega)
    subst A;rw [mr,nr];apply empty_word_all

theorem below_pair (ν:Measure ARM05.MarginInterval) [IsProbabilityMeasure ν] (B D:ℕ)
    (hd:0<D) (below:B<min (Fintype.card V) (Nat.log 2 D+2)) :
    ∃ m n:Model V D,(∃ i:V,multiplicity m.inc {i}≠multiplicity n.inc {i}) ∧
      ∀ A:Finset V,A.card≤B → ∀ R:ℕ,read ν m.inc A R=read ν n.inc A R := by
  cases B with
  | zero =>
    obtain ⟨i⟩:=Fintype.card_pos_iff.mp (show 0<Fintype.card V by omega)
    obtain ⟨m,n,hdif,hh⟩:=zero_pair ν D hd i
    exact ⟨m,n,⟨i,hdif⟩,hh⟩
  | succ t =>
    have hl : ¬Nat.log 2 D < t := by omega
    have hs : 2^t≤D:=le_of_not_gt (fun h=>hl ((Nat.log_lt_iff_lt_pow (by decide:1<2) hd.ne').mpr h))
    exact bad_pair ν t D (by omega) hs

/-- A single fixed admissible pair defeats every adaptive protocol of finitely
many fresh snapshots, every finite repeated-read tape and arbitrary independent
private randomization visible also to the estimator. Applies under the stronger
distinct-site cap; hard total cap follows from sites_le_depth. Measurability is
explicit: an ill-defined random decision rule is not called a probability law. -/
theorem all_budget_floor (ν:Measure ARM05.MarginInterval) [IsProbabilityMeasure ν]
    (B D:ℕ) (hd:0<D) (below:B<min (Fintype.card V) (Nat.log 2 D+2)) :
    ∃ g0 g1 : Model V D, ∃ i:V, multiplicity g0.inc {i}≠multiplicity g1.inc {i} ∧
    ∀ (R N:ℕ) (S:Type) [MeasurableSpace S] (ρ:Measure S) [IsProbabilityMeasure ρ]
      (policy:S→List (List Bool)→Tree V R) (guess:S→List (List Bool)→ℕ),
      (∀ s h path, (sites (policy s h) path).card≤B) →
      AEMeasurable (fun s=>(many (tape ν g0.inc R) (policy s) N []).map (guess s)) ρ →
      let p0:=estimated ρ (tape ν g0.inc R) policy guess N
      let p1:=estimated ρ (tape ν g1.inc R) policy guess N
      p0=p1 ∧ 1/2 ≤ max (p0.real ({multiplicity g0.inc {i}}:Set ℕ)ᶜ)
          (p1.real ({multiplicity g1.inc {i}}:Set ℕ)ᶜ) := by
  obtain ⟨m,n,⟨i,diff⟩,laws⟩ := below_pair ν B D hd below
  refine ⟨m,n,i,diff,?_⟩
  intro R N S _ ρ _ pol guess cap hm p0 p1
  have eq : p0=p1 := by
    apply congrArg (fun f=>ρ.bind f); funext s
    rw [many_law ν m.inc n.inc B (pol s) (cap s) (fun A hA=>laws A hA R) N []]
  letI : IsProbabilityMeasure p0 := estimated_prob ρ (tape ν m.inc R) pol guess N hm
  refine ⟨eq,?_⟩; rw [←eq]; exact two_point_floor p0 diff

#print axioms zero_pair
#print axioms below_pair
#print axioms all_budget_floor
end
end ARM05.Cap
