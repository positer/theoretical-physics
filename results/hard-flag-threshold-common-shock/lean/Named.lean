import Certificate
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace ARM05.Cap
noncomputable section
open Classical ARM05.Rect
variable {V E:Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
local instance : MeasurableSpace (List Bool) := ⊤

/-- Same physical schedule without any convention on the latent edge type. -/
def physicalRun (ν:Measure ARM05.MarginInterval) (g:V→Finset E) (B N k:ℕ) :=
    Measure.pi (fun A:Selected V B=>Measure.pi (fun _:Fin (2*k+1)=>
      Measure.pi (fun _:Fin N=>(tape ν g 1).map (run (askList (labels A.1))))))

theorem arbitrary_rep (ν:Measure ARM05.MarginInterval) [IsProbabilityMeasure ν]
    (g:V→Finset E) (D:ℕ) (degree:∀ i,(g i).card≤D) (active:∀ e,∃ i,e∈g i) :
    ∃ m:Model V D,multiplicity m.inc=multiplicity g ∧ ∀ B N k,
      physicalRun ν g B N k=histories ν m B N k := by
  obtain ⟨m,mm,mr⟩:=model_rep g D degree active ν
  refine ⟨m,mm,?_⟩
  intro B N k
  have one (A:Selected V B) : (tape ν g 1).map (run (askList (labels A.1)))=onePath ν m A.1 := by
    apply tree_law ν _ _ B
    · intro s;exact (sites_le_depth _ _).trans ((chosen_depth A.1).le.trans A.2)
    · exact fun T _=>(mr T 1).symm
  unfold physicalRun histories;apply congrArg Measure.pi;funext A;rw [one A]

/-- Uniform proper probability of recovering all support multiplicities.
N,k and estimator are chosen before seeing even the type of the unknown
finite shock family. Unlabeled parallel-column permutations are not targets. -/
theorem no_parametrization (ν:Measure ARM05.MarginInterval) [IsProbabilityMeasure ν]
    (H:ℝ→ℝ) (cal:Calibration ν H) (B D:ℕ) (hd:0<D) (hn:0<Fintype.card V)
    (ok:min (Fintype.card V) (Nat.log 2 D+2)≤B) {ε:ℝ} (he:0<ε) :
    ∃ (N k:ℕ) (f:Transcript V B N k→Finset V→ℕ), 0<N ∧
    ∀ (E':Type) [Fintype E'] [DecidableEq E'] (g:V→Finset E'),
      (∀ i,(g i).card≤D) → (∀ e,∃ i,e∈g i) →
      (physicalRun ν g B N k).real {w|∃ K:Finset V,K.Nonempty ∧ f w K≠multiplicity g K}≤ε := by
  obtain ⟨N,k,f,hN,hh⟩ := ((statistical_threshold ν H cal B D hd hn).mpr ok) ε he
  refine ⟨N,k,f,hN,?_⟩
  intro E' _ _ g dg active
  obtain ⟨m,hm,eq⟩:=arbitrary_rep ν g D dg active
  rw [eq,←hm];exact hh m

#print axioms arbitrary_rep
#print axioms no_parametrization
end
end ARM05.Cap
