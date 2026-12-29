import Coupling
import CapSamples
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace ARM05.Cap
noncomputable section
open Classical ARM05.Rect
variable {V E E' : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype E'] [DecidableEq E']

theorem relabel_mult (g:V→Finset E) (e:E≃E') (K:Finset V) :
    multiplicity (fun i=>(g i).map e.toEmbedding) K=multiplicity g K := by
  have hs (j:E) : support (fun i=>(g i).map e.toEmbedding) (e j)=support g j := by
    ext i; simp [support]
  have he : (Finset.univ.filter (fun j:E => support g j=K)).map e.toEmbedding =
      (Finset.univ.filter (fun j:E' => support (fun i=>(g i).map e.toEmbedding) j=K)) := by
    ext j'; obtain ⟨j,rfl⟩ := e.surjective j'; simp [hs]
  simpa [multiplicity] using (congrArg Finset.card he).symm

/-- Every finite labeled hypergraph of max degree D, including arbitrary
integer parallel multiplicities, has a legal numbered representative for
the probability bound. No padding with nonexistent true hyperedges. -/
theorem model_rep (g:V→Finset E) (D:ℕ) (dg:∀i,(g i).card≤D) (active:∀e,∃i,e∈g i)
    (ν:Measure ARM05.MarginInterval) [IsProbabilityMeasure ν] :
    ∃ model : Model V D, multiplicity model.inc=multiplicity g ∧
      ∀ (A:Finset V) (R:ℕ), read ν model.inc A R=read ν g A R := by
  have hm : Fintype.card E ≤ Fintype.card V*D := by
    calc Fintype.card E = (touched g univ).card := (hits_total g active).symm
         _ ≤ ∑ i:V,(g i).card := Finset.card_biUnion_le
         _ ≤ ∑ _i:V,D := Finset.sum_le_sum (fun i _ => dg i)
         _ = _ := by simp
  let m : Fin (Fintype.card V*D+1) := ⟨Fintype.card E,by omega⟩
  let e : E ≃ Fin m := Fintype.equivFin E
  let mG : Model V D := {
    m:=m
    inc:=fun i=>(g i).map e.toEmbedding
    deg:=fun i=>by simpa using dg i
    nonemptySupport:=fun j=>by
      obtain ⟨x,rfl⟩:=e.surjective j; obtain ⟨i,hi⟩:=active x
      exact ⟨i,Finset.mem_map_of_mem _ hi⟩ }
  refine ⟨mG,funext (relabel_mult g e),fun A R => ?_⟩
  exact (read_reindex ν g mG.inc A R e (fun i _ => rfl)).symm

#print axioms relabel_mult
#print axioms model_rep
end
end ARM05.Cap
