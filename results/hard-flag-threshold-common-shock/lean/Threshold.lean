import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Set Finset MeasureTheory
open scoped BigOperators ENNReal
namespace ARM05
noncomputable section

variable {V E : Type*} [DecidableEq E] [Fintype E]
def touched (inc : V → Finset E) (A : Finset V) : Finset E := A.biUnion inc
def margin (inc : V → Finset E) (hc : ∀ i, (inc i).Nonempty) (z : E → ℝ) (i : V) : ℝ :=
  ((inc i).image z).min' ((hc i).image _)

omit [DecidableEq E] [Fintype E] in
theorem lt_margin (inc : V → Finset E) (hc) (z : E → ℝ) (i : V) (t : ℝ) :
    t < margin inc hc z i ↔ ∀ e ∈ inc i, t < z e := by
  simp [margin]

def good (inc : V → Finset E) (hc : ∀ i, (inc i).Nonempty) (A : Finset V) (t : V → ℝ) : Set (E → ℝ) :=
  {z | ∀ i ∈ A, t i < margin inc hc z i}

omit [DecidableEq E] [Fintype E] in
theorem box_eq (inc : V → Finset E) (hc) (A : Finset V) (t : V → ℝ) :
    good inc hc A t = (Set.univ : Set E).pi (fun e => {x : ℝ | ∀ i ∈ A, e ∈ inc i → t i < x}) := by
  ext z
  simp only [good, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, lt_margin]
  constructor
  · intro h e i hi he; exact h i hi e he
  · intro h i hi e he; exact h e i hi he

omit [DecidableEq E] in
theorem actual_joint_survival (inc : V → Finset E) (hc) (A : Finset V) (t : V → ℝ)
    (μ : E → Measure ℝ) [∀ e, IsProbabilityMeasure (μ e)] :
    Measure.pi μ (good inc hc A t) =
      ∏ e, μ e {x : ℝ | ∀ i ∈ A, e ∈ inc i → t i < x} := by
  rw [box_eq, Measure.pi_pi]

omit [Fintype E] in
theorem equal_box (inc : V → Finset E) (hc) (A : Finset V) (t : ℝ) :
    good inc hc A (fun _ => t) = (touched inc A : Set E).pi (fun _ => Set.Ioi t) := by
  ext z
  simp only [good, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, touched,
    Finset.mem_biUnion, Set.mem_Ioi, lt_margin]
  constructor
  · intro h e ⟨i, hi, he⟩; exact h i hi e he
  · intro h i hi e he; exact h e ⟨i, hi, he⟩

theorem actual_subset_prob (inc : V → Finset E) (hc) (A : Finset V) (t : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measure.pi (fun _ : E => μ) (good inc hc A (fun _ => t)) = μ (Set.Ioi t) ^ (touched inc A).card := by
  rw [equal_box, Measure.pi_pi_finset]
  simp

theorem calibrated_prob (inc : V → Finset E) (hc) (A : Finset V) (t D : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (ht : (μ (Set.Ioi t)).toReal = Real.exp (-1 / D)) :
    (Measure.pi (fun _ : E => μ) (good inc hc A (fun _ => t))).toReal =
      Real.exp (-( (touched inc A).card : ℝ) / D) := by
  rw [actual_subset_prob, ENNReal.toReal_pow, ht, ← Real.exp_nat_mul]
  congr 1
  ring

/-- The actual law of a whole independently redrawn schedule, allowing different site subsets and cutoffs. -/
theorem fresh_shot_cylinder {N : ℕ} (inc : V → Finset E) (hc) (A : Fin N → Finset V)
    (t : Fin N → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measure.pi (fun _ : Fin N => Measure.pi (fun _ : E => μ))
      ((Set.univ : Set (Fin N)).pi (fun r => good inc hc (A r) (fun _ => t r))) =
        ∏ r, μ (Set.Ioi (t r)) ^ (touched inc (A r)).card := by
  rw [Measure.pi_pi]; simp only [actual_subset_prob]

theorem recover_count {E' : Type*} [DecidableEq E'] [Fintype E']
    (inc : V → Finset E) (hc) (inc' : V → Finset E') (hc') (A : Finset V) (t : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (h0 : 0 < (μ (Set.Ioi t)).toReal)
    (h1 : (μ (Set.Ioi t)).toReal < 1)
    (heq : Measure.pi (fun _ : E => μ) (good inc hc A (fun _ => t)) =
      Measure.pi (fun _ : E' => μ) (good inc' hc' A (fun _ => t))) :
    (touched inc A).card = (touched inc' A).card := by
  simp only [actual_subset_prob] at heq
  apply pow_right_injective₀ h0 h1.ne
  simpa only [ENNReal.toReal_pow] using congrArg ENNReal.toReal heq

#print axioms lt_margin
#print axioms box_eq
#print axioms actual_joint_survival
#print axioms equal_box
#print axioms actual_subset_prob
#print axioms calibrated_prob
#print axioms fresh_shot_cylinder
#print axioms recover_count
end
end ARM05

