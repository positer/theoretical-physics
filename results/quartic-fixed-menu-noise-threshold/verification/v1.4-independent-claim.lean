import GapBracket
open SACQ SACQHardware SACQTwoRead SACQTwoRead.FiniteNoise
open FiniteMenuPhase.ThreePoint

-- Restated with the raw experimental quantifiers, instead of the manuscript's risk notation.
namespace IndependentEditorialCheck
noncomputable section
abbrev noise : ℝ := 87914694500000000 / 133165157503793247
abbrev baseline : ℝ := 1230805723 / 84809006028
def achievableRaw {ι : Type*} (P : ι → Probe) (bound : ℝ) : Prop :=
  ∃ f : (ι → ℝ) → ℝ, ∀ s : Prior ℝ 2,
  integral s id = 0 ∧ integral s (· ^ 2) = 1 / 4 →
  ∀ y : ι → ℝ, (∀ i, |y i - integral s (q (P i).c (P i).d (P i).e (P i).B (P i).A)| ≤ noise) →
    |f y - integral s (fun x => 1 / (2 - x))| ≤ bound
theorem physical_iff {ι : Type*} (P : ι → Probe) (bound : ℝ) :
    achievableRaw P bound ↔ minimax P noise ≤ bound := minimax_iff P (by norm_num [noise])

theorem attained_true_two_and_all :
    ∃ (P : Fin 2 → Probe) (δ : ℝ),
      371954 / 10^14 < δ ∧ δ ≤ 371956 / 10^14 ∧
      (∀ b : ℝ, achievableRaw (id : Probe → Probe) b ↔ baseline ≤ b) ∧
      (∀ b : ℝ, achievableRaw P b ↔ baseline + δ ≤ b) ∧
      (∀ (Q : Fin 2 → Probe) (b : ℝ), achievableRaw Q b → baseline + δ ≤ b) := by
  obtain ⟨P,δ,hδl,hδu,att,least⟩ := ExplicitTwoGap.optimal_bracket
  rw [exact_all] at att least
  refine ⟨P,δ,hδl,hδu,?_,?_,?_⟩
  · intro b; rw [physical_iff]; change minimax (id : Probe → Probe) e ≤ b ↔ r ≤ b
    rw [exact_all]
  · intro b; rw [physical_iff]; change minimax P e ≤ b ↔ r + δ ≤ b
    rw [att]
  · intro Q b hb; exact (least Q).trans ((physical_iff Q b).mp hb)
#print axioms attained_true_two_and_all
#check ExplicitTwoGap.upper_physical_fin
#check FixedMenuGap.optimum_attained
#check FiniteMenuPhase.ThreePoint.exact_minimum_three
end
end IndependentEditorialCheck
