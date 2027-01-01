import UniformAudit
open SACQHardware SACQTwoRead SACQTwoRead.FiniteNoise
noncomputable section
namespace IndependentGate
/-- Directly quantified, independent gate expression; no assumed optimum or numeric gap. -/
theorem exact_witness :
  ∃ (P : Fin 2 → Probe) (d : ℝ), 0 < d ∧
  minimax (id:Probe→Probe) (87914694500000000/133165157503793247) =
    1230805723/84809006028 ∧
  minimax P (87914694500000000/133165157503793247) = 1230805723/84809006028 + d ∧
  ∀ Q : Fin 2 → Probe, 1230805723/84809006028 + d ≤
    minimax Q (87914694500000000/133165157503793247) := by
  obtain ⟨P,d,hd,hm,hq⟩ := FixedMenuGap.uniform_two_read_gap
  rw [FiniteMenuPhase.ThreePoint.exact_all] at hm hq
  exact ⟨P,d,hd,FiniteMenuPhase.ThreePoint.exact_all,hm,hq⟩
theorem physical_modulus {ι : Type*} (P Q : ι → Probe) (ε d : ℝ)
  (he : 0 < ε) (hd : 0 ≤ d)
  (hn : ∀ i x, -1 ≤ x → x ≤ 1 →
  |q (P i).c (P i).d (P i).e (P i).B (P i).A x -
   q (Q i).c (Q i).d (Q i).e (Q i).B (Q i).A x| ≤ d) :
  |minimax P ε - minimax Q ε| ≤ d / (27*(ε+d)) :=
    FixedMenuGap.menu_modulus P Q he hd hn
theorem noise_monotone_bound {ι : Type*} (P : ι → Probe) (a b : ℝ)
  (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a) :
  0 ≤ minimax P a - minimax P b ∧ minimax P a - minimax P b ≤ (a-b)/(27*a) :=
    FixedMenuGap.noise_modulus P hb hba ha
theorem minimax_is_attained_physical (ε : ℝ) (he : 0 < ε) :
  ∃ P : Fin 2 → Probe, feasibleFor P ε (minimax P ε) ∧
  ∀ Q : Fin 2 → Probe, minimax P ε ≤ minimax Q ε := by
  obtain ⟨P,hP⟩ := FixedMenuGap.optimum_attained he
  exact ⟨P, (minimax_iff P he.le).mpr le_rfl,hP⟩
#print axioms exact_witness
#print axioms physical_modulus
#print axioms noise_monotone_bound
#print axioms minimax_is_attained_physical
end IndependentGate
