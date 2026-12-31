import ThreePointNecessity
open Set SACQTwoRead SACQTwoRead.FiniteNoise
noncomputable section
namespace FiniteMenuPhase.ThreePoint
/-- Every fixed menu with at most two real bounded probes has strictly worse minimax
risk at this one noise level. The claim is pointwise in the menu. -/
theorem fewer_than_three {n : ℕ} (hn : n ≤ 2) (P : Fin n → Probe) : r < minimax P e := by
  have pad (place : Fin n → Bool) (Q : Bool → Probe) (same : ∀ i, Q (place i)=P i) :
      r < minimax P e := by
    by_contra! better
    obtain ⟨f,hf⟩ := (minimax_iff P (by norm_num [e])).mpr better
    have hq : feasibleFor Q e r := by
      refine ⟨fun y => f (fun i => y (place i)),fun s hs y hy => hf s hs _ ?_⟩
      intro i;simpa only [same i] using hy (place i)
    exact (not_lt_of_ge ((minimax_iff Q (by norm_num [e])).mp hq)) (two_impossible Q)
  have three : n=0 ∨ n=1 ∨ n=2 := by omega
  rcases three with rfl|rfl|rfl
  · exact pad Fin.elim0 (fun _ => probe0) (fun i => Fin.elim0 i)
  · exact pad (fun _ => false) (fun _ => P 0) (by intro i; fin_cases i; rfl)
  · exact pad (fun i => decide (i=1)) (fun b => if b then P 1 else P 0) (by intro i; fin_cases i <;> rfl)

/-- The fixed nonadaptive minimum number of reads for exact all-probe minimax
risk is three. Quantifiers are over true pointwise bounded quartics, true two-atom
laws, bounded errors in the full interval, and arbitrary decoders. -/
theorem exact_minimum_three :
    minimax (id:Probe→Probe) e = r ∧ minimax menu e=r ∧
    ∀ (n:ℕ), n<3 → ∀ P:Fin n→Probe, r<minimax P e :=
  ⟨exact_all,exact_three_menu,fun _ h _ => fewer_than_three (by omega) _⟩
#print axioms exact_minimum_three
end FiniteMenuPhase.ThreePoint
