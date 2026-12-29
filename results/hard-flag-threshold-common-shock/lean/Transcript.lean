import Boost
import RealSchedule
import ZeroAdaptive
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace ARM05.Cap
noncomputable section
open Classical ARM05.Rect ARM05.Physical
variable {V:Type} [Fintype V] [DecidableEq V]
local instance : MeasurableSpace (List Bool) := ⊤

/-- The *observable* outputs are bit transcripts of actual finite query
trees—not all vertex flags, and not real-valued moment oracles. -/
def onePath (ν:Measure ARM05.MarginInterval) {D:ℕ} (g:Model V D) (A:Finset V) :=
  (tape ν g.inc 1).map (run (askList (labels A)))

def histories {D:ℕ} (ν:Measure ARM05.MarginInterval) (g:Model V D) (B N k:ℕ) :=
  Measure.pi (fun A:Selected V B=>Measure.pi (fun _:Fin (2*k+1) =>
    Measure.pi (fun _:Fin N=>onePath ν g A.1)))
def graded {D:ℕ} (ν:Measure ARM05.MarginInterval) (g:Model V D) (B N k:ℕ) :=
  Measure.pi (fun A:Selected V B=>Measure.pi (fun _:Fin (2*k+1) =>
    Measure.pi (fun _:Fin N=>read ν g.inc A.1 1)))
abbrev Transcript (V:Type) [Fintype V] (B N k:ℕ) := Selected V B → Fin (2*k+1) → Fin N → List Bool
def recode {B N k:ℕ} (w:Transcript V B N k) (A:Selected V B) (j:Fin (2*k+1)) (l:Fin N) :=
  decode A.1 (w A j l)

theorem graded_actual {D:ℕ} (ν:Measure ARM05.MarginInterval) [IsProbabilityMeasure ν]
    (g:Model V D) (B N k:ℕ) :
    MeasurePreserving (recode (V:=V) (B:=B) (N:=N) (k:=k)) (histories ν g B N k) (graded ν g B N k) := by
  letI pp (A:Selected V B) : IsProbabilityMeasure (read ν g.inc A.1 1) := by unfold read;infer_instance
  have single (A:Selected V B) : MeasurePreserving (decode A.1) (onePath ν g A.1) (read ν g.inc A.1 1) :=
    ⟨measurable_of_countable _,chosen_pushforward ν g.inc A.1⟩
  exact measurePreserving_pi _ _ (fun A=>measurePreserving_pi _ _ (fun _=>measurePreserving_pi _ _ (fun _=>single A)))

/-- A single estimator shared by every hidden graph of known bounded degree.
Only its reference calibration, not the graph, occurs in its definition. -/
def estimate (D B N k:ℕ) (ν:Measure ARM05.MarginInterval) (u:ℝ)
    (w:Transcript V B N k) : Finset V→ℕ :=
  output D B ν u (fun A=>middle (fun j=>sampleMean moment (recode w A j)))

theorem actual_logrisk {D N:ℕ} (ν:Measure ARM05.MarginInterval) [IsProbabilityMeasure ν]
    (H:ℝ→ℝ) (cal:Calibration ν H) {a b:ℝ} (ha:a∈Ioo (0:ℝ) (1/2))
    (hb:b∈Ioo (0:ℝ) (1/2)) (hab:a<b) (t:ℕ) (ad:D<2^t ∨ Fintype.card V≤t+1)
    (g:Model V D) (hN:0<N) (k:ℕ) (budget:1/(N:ℝ)/(rmin V D H a b)^2≤1/8) :
    (histories ν g (t+1) N k).real
       {w|∃ K:Finset V,K.Nonempty ∧ estimate D (t+1) N k ν (rmin V D H a b) w K≠multiplicity g.inc K}
       ≤ Fintype.card (Selected V (t+1)) * Real.exp (-9*((2*k+1:ℕ):ℝ)/32) := by
  let bad := {w:(A:Selected V (t+1))→Fin (2*k+1)→Fin N→A.1→Fin 1→Bool |
    ∃ K:Finset V,K.Nonempty ∧ output D (t+1) ν (rmin V D H a b)
       (fun A=>middle (fun j=>sampleMean moment (w A j))) K≠multiplicity g.inc K}
  have hp:=graded_actual ν g (t+1) N k
  change (histories ν g (t+1) N k).real (recode ⁻¹' bad) ≤ _
  rw [hp.measureReal_preimage (Set.toFinite bad).measurableSet.nullMeasurableSet]
  exact cap_logconfidence ν H cal ha hb hab t ad g hN k budget

/-- For each desired tolerance there is ONE N,k for all allowed hidden
graphs; above the threshold this estimator is uniformly consistent. The
choice does not see g. Below the threshold see all_budget_floor. -/
theorem uniform_achieve {D:ℕ} (ν:Measure ARM05.MarginInterval) [IsProbabilityMeasure ν]
    (H:ℝ→ℝ) (cal:Calibration ν H) {a b:ℝ} (ha:a∈Ioo (0:ℝ) (1/2))
    (hb:b∈Ioo (0:ℝ) (1/2)) (hab:a<b) (t:ℕ) (ad:D<2^t ∨ Fintype.card V≤t+1)
    {ε:ℝ} (hε:0<ε) :
    ∃ N k:ℕ,0<N ∧ ∀ g:Model V D, (histories ν g (t+1) N k).real
      {w|∃ K:Finset V,K.Nonempty ∧ estimate D (t+1) N k ν (rmin V D H a b) w K≠multiplicity g.inc K}≤ε := by
  let u := rmin V D H a b
  have hu : 0<u := rmin_pos D H hab (cal.positive _ ha)
  obtain ⟨N,hN,hn⟩:=exists_budget 1 hu (show (0:ℝ)<1/8 by norm_num)
  have budget : 1/(N:ℝ)/u^2≤1/8 := by simpa using hn.le
  let K:ℝ:=Fintype.card (Selected V (t+1))
  have hK : 0<K := by
    have ne : Nonempty (Selected V (t+1)) := ⟨⟨∅,by simp⟩⟩
    dsimp [K]; exact_mod_cast Fintype.card_pos_iff.mpr ne
  obtain ⟨k,hk⟩:=exists_nat_gt ((32/9:ℝ)*Real.log (K/ε))
  refine ⟨N,k,hN,fun g=>(actual_logrisk ν H cal ha hb hab t ad g hN k budget).trans (risk_design hK hε k ?_)⟩
  push_cast;linarith [show 0≤(k:ℝ) by positivity]

#print axioms graded_actual
#print axioms actual_logrisk
#print axioms uniform_achieve
end
end ARM05.Cap
