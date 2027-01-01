import RiskContinuous
import ThreePointExact
open Set SACQHardware SACQTwoRead SACQTwoRead.FiniteNoise
noncomputable section
namespace FixedMenuGap
theorem optimum_attained {ε : ℝ} (he : 0<ε) :
    ∃ P : Fin 2 → Probe, ∀ Q : Fin 2 → Probe, minimax P ε ≤ minimax Q ε := by
  obtain ⟨a,ha,hm⟩ := menus_compact.exists_isMinOn menus_nonempty (continuous_risk ε).continuousOn
  refine ⟨asMenu a ha,?_⟩
  intro Q
  have hv := hm (fromMenu_mem Q)
  change risk ε a ≤ risk ε (fromMenu Q) at hv
  rwa [risk_eq _ ha he,risk_eq _ (fromMenu_mem Q) he,menu_retraction Q] at hv
open FiniteMenuPhase.ThreePoint
/-- At the exact phase witness of technical note #7 the excess of the best two-read menu
over the all-probe minimax is strictly positive, not just pointwise positive. -/
theorem uniform_two_read_gap :
    ∃ (P : Fin 2 → Probe) (δ : ℝ), 0 < δ ∧
    minimax P e = minimax (id : Probe → Probe) e + δ ∧
    ∀ Q : Fin 2 → Probe, minimax (id : Probe → Probe) e + δ ≤ minimax Q e := by
  obtain ⟨P,hP⟩ := optimum_attained (show 0<e by norm_num [e])
  have h := fewer_than_three (n:=2) (by decide) P
  rw [exact_all]
  exact ⟨P,minimax P e-r,sub_pos.mpr h,by ring, fun Q => by linarith [hP Q]⟩
#print axioms optimum_attained
#print axioms uniform_two_read_gap
end FixedMenuGap
