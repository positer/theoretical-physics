import Transcript
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace ARM05.Cap
noncomputable section
open Classical ARM05.Rect
variable {V:Type} [Fintype V] [DecidableEq V]
local instance : MeasurableSpace (List Bool) := ⊤

/-- Uniform statistical recovery from *actual* hard-capped decision-tree
transcripts. Arbitrary (possibly inefficient) postprocessing is allowed.
Target is all nonempty labeled supports simultaneously. -/
def Uniform (ν:Measure ARM05.MarginInterval) (V:Type) [Fintype V] [DecidableEq V] (B D:ℕ) : Prop :=
  ∀ ε:ℝ,0<ε → ∃ (N k:ℕ) (f:Transcript V B N k→Finset V→ℕ),0<N ∧ ∀ g:Model V D,
    (histories ν g B N k).real {w|∃ K:Finset V,K.Nonempty ∧ f w K≠multiplicity g.inc K} ≤ ε

instance path_prob (ν:Measure ARM05.MarginInterval) [IsProbabilityMeasure ν] {D:ℕ} (g:Model V D) (A:Finset V):
    IsProbabilityMeasure (onePath ν g A) := by
  unfold onePath
  infer_instance

theorem rotation_law (ν:Measure ARM05.MarginInterval) [IsProbabilityMeasure ν] {D B:ℕ}
    (m n:Model V D) (same:∀ A:Finset V,A.card≤B → read ν m.inc A 1=read ν n.inc A 1) (N k:ℕ) :
    histories ν m B N k=histories ν n B N k := by
  have hA (A:Selected V B) : onePath ν m A.1=onePath ν n A.1 := by
    apply tree_law ν _ _ B _ _ same
    intro path; exact (sites_le_depth _ _).trans ((chosen_depth A.1).le.trans A.2)
  unfold histories; apply congrArg Measure.pi; funext A;rw [hA A]

/-- The confidence threshold itself, not just injectivity of ideal laws.
The matching fully randomized/adaptive lower bound is all_budget_floor. -/
theorem statistical_threshold (ν:Measure ARM05.MarginInterval) [IsProbabilityMeasure ν]
    (H:ℝ→ℝ) (cal:Calibration ν H) (B D:ℕ) (hd:0<D) (hn:0<Fintype.card V) :
    Uniform ν V B D ↔ min (Fintype.card V) (Nat.log 2 D+2)≤B := by
  constructor
  · intro h;by_contra! below
    obtain ⟨m,n,⟨i,diff⟩,laws⟩ := below_pair ν B D hd below
    obtain ⟨N,k,f,hN,hh⟩:=h (1/3) (by norm_num)
    have eq:=rotation_law ν m n (fun A hA=>laws A hA 1) N k
    let P:=histories ν m B N k
    letI : IsProbabilityMeasure P := by dsimp [P,histories];infer_instance
    let fi:=fun w:Transcript V B N k=>f w {i}
    have hfi:Measurable fi:=measurable_of_countable _
    let Q:=P.map fi
    letI : IsProbabilityMeasure Q := by dsimp [Q];infer_instance
    have two:=two_point_floor Q diff
    have bound (j:Model V D) (he:P=histories ν j B N k) :
        Q.real ({multiplicity j.inc {i}}:Set ℕ)ᶜ ≤ 1/3 := by
      letI : IsProbabilityMeasure (histories ν j B N k) := by unfold histories;infer_instance
      dsimp [Q]
      rw [map_measureReal_apply hfi (MeasurableSet.singleton _).compl,he]
      apply (measureReal_mono _).trans (hh j)
      intro w hw
      exact ⟨{i},Finset.singleton_nonempty i,hw⟩
    have u:=max_le (bound m rfl) (bound n eq)
    linarith
  · intro ok
    cases B with
    | zero => omega
    | succ t =>
      have ad : D<2^t ∨ Fintype.card V≤t+1 := by
        by_cases h:Fintype.card V≤t+1
        · exact .inr h
        · exact .inl ((Nat.log_lt_iff_lt_pow (by decide:1<2) hd.ne').mp (by omega))
      intro ε hε
      obtain ⟨N,k,hN,hk⟩:=uniform_achieve ν H cal (show (1/8:ℝ)∈Set.Ioo 0 (1/2) by constructor <;> norm_num)
        (show (1/4:ℝ)∈Set.Ioo 0 (1/2) by constructor <;> norm_num) (by norm_num) t ad hε
      exact ⟨N,k,estimate D (t+1) N k ν (rmin V D H (1/8) (1/4)),hN,hk⟩

theorem statistical_power {γ:ℝ} (hγ:0<γ) (B D:ℕ) (hd:0<D) (hn:0<Fintype.card V) :
    Uniform (powerLaw γ) V B D ↔ min (Fintype.card V) (Nat.log 2 D+2)≤B := by
  letI : Fact (0<γ) := ⟨hγ⟩
  exact statistical_threshold (powerLaw γ) (powerH γ) (actual_power_calibration hγ) B D hd hn

#print axioms rotation_law
#print axioms statistical_threshold
#print axioms statistical_power
end
end ARM05.Cap
