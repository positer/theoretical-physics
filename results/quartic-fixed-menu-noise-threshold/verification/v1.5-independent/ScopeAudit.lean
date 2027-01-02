import AllFive
import ColdAll

open QStrip QStrip.Cert SACQTwoRead.FiniteNoise

namespace RestoreScope
theorem actual_risk_of_shorter {n m : ℕ} {v : ℝ} (ex : Exact v n)
    (eps : 0 ≤ noiseAt v) (hm : m < n)
    (P : Fin m → QStrip.Probe) (hp : ∀ i, (P i).Admissible) :
    riskAt v < minimax (fun i => packed (P i) (hp i)) (noiseAt v) := by
  apply lt_of_not_ge
  intro small
  have yes := (minimax_iff (fun i => packed (P i) (hp i)) eps).2 small
  exact (Nat.not_le_of_gt hm) (ex.2.1 m P hp yes)

theorem any_detector_iff {n : ℕ} {v r : ℝ} (h : QStrip.Universal.Complete v n)
    (eps : 0 ≤ noiseAt v) :
    feasibleFor (id : SACQTwoRead.Probe → _) (noiseAt v) r ↔ riskAt v ≤ r := by
  rw [minimax_iff _ eps, h.2]

#print axioms actual_risk_of_shorter
#print axioms any_detector_iff
end RestoreScope
