import Adaptive
import Witness
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace ARM05.Cap
noncomputable section
open Classical ARM05.Rect

variable {V : Type} [Fintype V] [DecidableEq V] {R : ℕ}
local instance : MeasurableSpace (List Bool) := ⊤
local instance : MeasurableSpace (List (List Bool)) := ⊤

/-- Worst-case count of all reads (repetitions charged individually).
Bounding this implies the less restrictive per-path distinct-label bound. -/
def depth : Tree V R→ℕ
| .done => 0
| .ask _ _ l h => max (depth l) (depth h)+1

theorem sites_le_depth (T:Tree V R) (s:List Bool) : (sites T s).card≤depth T := by
  induction T generalizing s with
  | done => simp [sites,depth]
  | ask i r l h ihl ihh =>
    cases s with
    | nil => simp [sites]
    | cons b s =>
      cases b
      · exact (Finset.card_insert_le i _).trans
          (Nat.add_le_add_right ((ihl s).trans (le_max_left _ _)) _)
      · exact (Finset.card_insert_le i _).trans
          (Nat.add_le_add_right ((ihh s).trans (le_max_right _ _)) _)

def estimated {S : Type*} [MeasurableSpace S] (ρ:Measure S) (μ:Measure (V→Fin R→Bool))
    (policy:S→List (List Bool)→Tree V R) (guess:S→List (List Bool)→ℕ) (N:ℕ) :=
  ρ.bind (fun s => (many μ (policy s) N []).map (guess s))

theorem estimated_prob {S : Type*} [MeasurableSpace S] (ρ:Measure S) [IsProbabilityMeasure ρ]
    (μ:Measure (V→Fin R→Bool)) [IsProbabilityMeasure μ]
    (policy:S→List (List Bool)→Tree V R) (guess:S→List (List Bool)→ℕ) (N:ℕ)
    (hm:AEMeasurable (fun s=>(many μ (policy s) N []).map (guess s)) ρ) :
    IsProbabilityMeasure (estimated ρ μ policy guess N) := by
  refine ⟨?_⟩; rw [estimated,Measure.bind_apply MeasurableSet.univ hm]
  have one (s:S) : ((many μ (policy s) N []).map (guess s)) Set.univ=1 := by
    letI := histories_prob μ (policy s) N []; exact measure_univ
  simp only [one,lintegral_const,measure_univ,mul_one]

/-- A single fixed admissible pair defeats every adaptive protocol of finitely
many fresh snapshots, every finite repeated-read tape and arbitrary independent
private randomization visible also to the estimator. Applies under the stronger
distinct-site cap; hard total cap follows from sites_le_depth. Measurability is
explicit: an ill-defined random decision rule is not called a probability law. -/
theorem adaptive_minimax_floor (ν:Measure ARM05.MarginInterval) [IsProbabilityMeasure ν]
    (t D:ℕ) (room:t+1<Fintype.card V) (large:2^t≤D) :
    ∃ g0 g1 : Model V D, ∃ i:V, multiplicity g0.inc {i}≠multiplicity g1.inc {i} ∧
    ∀ (R N:ℕ) (S:Type) [MeasurableSpace S] (ρ:Measure S) [IsProbabilityMeasure ρ]
      (policy:S→List (List Bool)→Tree V R) (guess:S→List (List Bool)→ℕ),
      (∀ s h path, (sites (policy s h) path).card≤t+1) →
      AEMeasurable (fun s=>(many (tape ν g0.inc R) (policy s) N []).map (guess s)) ρ →
      let p0:=estimated ρ (tape ν g0.inc R) policy guess N
      let p1:=estimated ρ (tape ν g1.inc R) policy guess N
      p0=p1 ∧ 1/2 ≤ max (p0.real ({multiplicity g0.inc {i}}:Set ℕ)ᶜ)
          (p1.real ({multiplicity g1.inc {i}}:Set ℕ)ᶜ) := by
  obtain ⟨m,n,⟨i,diff⟩,laws⟩ := bad_pair ν t D room large
  refine ⟨m,n,i,diff,?_⟩
  intro R N S _ ρ _ pol guess cap hm p0 p1
  have eq : p0=p1 := by
    apply congrArg (fun f=>ρ.bind f); funext s
    rw [many_law ν m.inc n.inc (t+1) (pol s) (cap s) (fun A hA=>laws A hA R) N []]
  letI : IsProbabilityMeasure p0 := estimated_prob ρ (tape ν m.inc R) pol guess N hm
  refine ⟨eq,?_⟩; rw [←eq]; exact two_point_floor p0 diff

#print axioms sites_le_depth
#print axioms estimated_prob
#print axioms adaptive_minimax_floor
end
end ARM05.Cap
