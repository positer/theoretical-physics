import TwoNearExact
noncomputable section
open Set SACQ SACQHardware SACQClosed SACQBranch SACQOuter SACQChord SACQActual
open SACQTwoRead.FiniteNoise.Lower SACQTwoRead.FiniteNoise.Switch
namespace SACQTwoRead.FiniteNoise.TwoNear

theorem overlap {tc : ℝ} (l : lroot<tc) (u : tc<uroot) (zero : P tc=0) :
    eps (6/25)< M tc/2 ∧ M tc/2 < eps (11/50) := by
  have tp := lt_trans (by norm_num [lroot] : 0<lroot) l
  have tu := lt_trans u (by norm_num [uroot] : uroot<1)
  obtain ⟨v,vl,_,w,full,_,_⟩ := branchOptimizer tp tu zero.le
  have denom : 0 < 2*(7-4*tc) := by linarith
  have ub : rho tc<3/2-W (11/50) := by
    unfold rho; apply (div_lt_iff₀ denom).mpr
    norm_num [W,uroot] at u ⊢; linarith
  have lb : 3/2-W (6/25)<rho tc := by
    unfold rho; apply (lt_div_iff₀ denom).mpr
    norm_num [W,lroot] at l ⊢; linarith
  have vlow : 11/50<v := by
    by_contra! h
    have m : W v≤W (11/50) := add_le_add h (pow_le_pow_left₀ vl h 3)
    linarith
  have vhigh : v<6/25 := by
    by_contra! h
    have m : W (6/25)≤W v := add_le_add h (pow_le_pow_left₀ (by norm_num) h 3)
    linarith
  have m : M tc/2=eps v := by
    rw [full]; unfold Cr eps width
    rw [w]; ring
  rw [m]
  have h0 : v∈Icc (11/50:ℝ) (6/25) := ⟨vlow.le,vhigh.le⟩
  exact ⟨epsDecreases h0 (by constructor <;> norm_num) vhigh,
     epsDecreases (by constructor <;> norm_num) h0 vlow⟩

theorem exactNewWindow :
    ∃ tc : ℝ, lroot<tc ∧ tc<uroot ∧ P tc=0 ∧
      eps (6/25)<M tc/2 ∧ M tc/2<eps (11/50) ∧
      (∀ ε, eps (6/25)≤ε → ε<M tc/2 →
        ∃ v : ℝ, ∃ lv : 11/50≤v, ∃ uv : v≤6/25, eps v=ε ∧
          minimax (two (trueZ 0 (by norm_num) (by norm_num))
             (trueZ v (by linarith) (by linarith))) ε=s v/63 ∧
          minimax (id : Probe→Probe) ε=s v/63 ∧ bestTwo ε=s v/63 ∧ s v/63<bestOne ε) ∧
      (∀ ε, eps (6/25)≤ε → bestTwo ε=minimax (id : Probe→Probe) ε) := by
  obtain ⟨tc,l,u,z,phase⟩ := exactPhaseDiagram
  obtain ⟨left,right⟩ := overlap l u z
  have ep : 0<eps (6/25) := by norm_num [eps,width,zB,zA,zc,z3,z4,W]
  refine ⟨tc,l,u,z,left,right,?_,?_⟩
  · intro ε el ec
    obtain ⟨v,⟨iv,eq⟩,_⟩ := noiseIndexed el (ec.trans right).le
    obtain ⟨p,a,b⟩ := exactPhysical iv.1 iv.2
    have strict := (phase ε (ep.le.trans el)).1.mpr ⟨ep.trans_le el,ec⟩
    rw [eq] at p a b
    exact ⟨v,iv.1,iv.2,eq,p,a,b,b ▸ strict⟩
  · intro ε el
    by_cases ec : M tc/2≤ε
    · exact ((phase ε (ep.le.trans el)).2 (Or.inr ec)).2
    · obtain ⟨v,⟨iv,eq⟩,_⟩ := noiseIndexed el ((lt_of_not_ge ec).trans right).le
      obtain ⟨_,a,b⟩ := exactPhysical iv.1 iv.2
      simpa [eq] using b.trans a.symm

theorem endpointBrackets :
    663372387451988/10^15 < eps (6/25) ∧ eps (6/25) < 663372387451990/10^15 ∧
    668522759172414/10^15 < eps (11/50) ∧ eps (11/50) < 668522759172416/10^15 := by
  norm_num [eps,width,zB,zA,z3,z4,zc,W]
#print axioms exactNewWindow
#print axioms endpointBrackets
end SACQTwoRead.FiniteNoise.TwoNear
