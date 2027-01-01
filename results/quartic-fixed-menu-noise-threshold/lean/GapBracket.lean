import GapCertificates
import TwoNearGate
open SACQHardware SACQTwoRead SACQTwoRead.ZLocal SACQTwoRead.FiniteNoise
open FiniteMenuPhase.ThreePoint
open SACQTwoRead.FiniteNoise.Lower
noncomputable section
namespace ExplicitTwoGap
abbrev upperMargin : ℝ := 371956/10^14
abbrev upperRisk : ℝ := r+upperMargin
abbrev ep1 : ℝ := 22526652284555/100000000000000
abbrev ep2 : ℝ := 25262034058327/100000000000000
abbrev upperProbe1 := probe ep1 (by norm_num) (by norm_num)
abbrev upperProbe2 := probe ep2 (by norm_num) (by norm_num)
abbrev splitG : ℝ := 42208590556816587/100000000000000000

/-- An explicit feasible pair for the full class, checked with the exact endpoint theorem
at a rational split in the G parameter. No floating optimizer or discretized universe. -/
theorem upper_physical_bool :
    minimax (two upperProbe1 upperProbe2) e ≤ upperRisk := by
  apply (minimax_iff _ (show 0 ≤ e by norm_num [e])).mp
  have ok := SACQTwoRead.FiniteNoise.TwoNear.twoGateClosed
    (p:=upperProbe1) (q:=upperProbe2) (k:=32*upperRisk) (ε:=e) (split:=splitG)
    (by norm_num [upperRisk,r,upperMargin])
    (by norm_num [SACQActual.L,splitG])
    (by norm_num [SACQActual.H,splitG,upperRisk,r,upperMargin])
    (by norm_num [upperProbe1,ep1,probe,c4,SACQTwoRead.ZLocal.M,K])
    (by norm_num [upperProbe1,ep1,probe,c3,c4,SACQTwoRead.ZLocal.M,K,U])
    (by norm_num [upperProbe2,ep2,probe,c4,SACQTwoRead.ZLocal.M,K])
    (by norm_num [upperProbe2,ep2,probe,c3,c4,SACQTwoRead.ZLocal.M,K,U])
    (by norm_num [upperProbe1,ep1,probe,c3,c4,SACQTwoRead.ZLocal.M,K,U,e,upperRisk,r,upperMargin,
      SACQChord.gap,SACQChord.obs,SACQChord.tau,SACQActual.Z,SACQActual.L,obsGap])
    (by norm_num [upperProbe1,ep1,probe,c3,c4,SACQTwoRead.ZLocal.M,K,U,e,upperRisk,r,upperMargin,
      SACQChord.gap,SACQChord.obs,SACQChord.tau,SACQActual.Z,splitG,obsGap])
    (by norm_num [upperProbe2,ep2,probe,c3,c4,SACQTwoRead.ZLocal.M,K,U,e,upperRisk,r,upperMargin,
      SACQChord.gap,SACQChord.obs,SACQChord.tau,SACQActual.Z,splitG,obsGap])
    (by norm_num [upperProbe2,ep2,probe,c3,c4,SACQTwoRead.ZLocal.M,K,U,e,upperRisk,r,upperMargin,
      SACQChord.gap,SACQChord.obs,SACQChord.tau,SACQActual.Z,SACQActual.H,obsGap])
  rw [show 32*upperRisk/32=upperRisk by ring] at ok
  exact ok

abbrev upperMenu : Fin 2 → Probe := ![upperProbe1,upperProbe2]
/-- Same feasible pair in the canonical two-read tuple encoding. -/
theorem upper_physical_fin : minimax upperMenu e ≤ upperRisk := by
  have he : 0 ≤ e := by norm_num [e]
  obtain ⟨d,hd⟩ := (minimax_iff _ he).mpr upper_physical_bool
  apply (minimax_iff _ he).mp
  refine ⟨fun y => d (fun b => if b then y 1 else y 0),?_⟩
  intro s hs y hy
  apply hd s hs
  intro b
  cases b
  · exact hy 0
  · exact hy 1

/-- The *attained* best fixed two-probe physical excess is enclosed in the explicit
width-2e-14 interval. The exhibited pair need not be an optimizer. -/
theorem optimal_bracket : ∃ (P : Fin 2 → Probe) (δ : ℝ),
    371954/10^14 < δ ∧ δ ≤ 371956/10^14 ∧
    minimax P e = minimax (id : Probe → Probe) e + δ ∧
    ∀ Q : Fin 2 → Probe, minimax (id : Probe → Probe) e + δ ≤ minimax Q e := by
  obtain ⟨P,δ,hδ,eq,hall⟩ := attained_gap
  refine ⟨P,δ,hδ,?_,eq,hall⟩
  have h := (hall upperMenu).trans upper_physical_fin
  rw [exact_all] at h
  change r+δ ≤ r+371956/10^14 at h
  linarith only [h]
end ExplicitTwoGap
