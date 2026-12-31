import Inverse
import Zero
open SACQ SACQHardware SACQClosed SACQBranch
noncomputable section
namespace SACQOuter
/-- Complete minimax trichotomy for the physical, single-quartic, two-atom experiment. -/
theorem fullPhysical (ε : ℝ) (e0 : 0≤ε) :
    (ε=0 ∧ IsLeast {r : ℝ | achievable ε r} 0) ∨
    (0<ε ∧ ε<3/4 ∧ ∃! t : ℝ, t∈Set.Ioo (0:ℝ) 1 ∧ M t=2*ε ∧
      IsLeast {r : ℝ | achievable ε r} (t/63)) ∨
    (3/4≤ε ∧ IsLeast {r : ℝ | achievable ε r} (1/63)) := by
  rcases e0.eq_or_lt with z|p
  · subst ε; exact Or.inl ⟨rfl,(zeroNoise 0).mpr le_rfl,fun r h => (zeroNoise r).mp h⟩
  · by_cases u : ε<3/4
    · obtain ⟨t,it,eq,least⟩:=minimaxInterior p u
      refine Or.inr (Or.inl ⟨p,u,t,⟨it,eq,least⟩,?_⟩)
      rintro y ⟨iy,ey,_⟩
      exact (inverseNoise p u).unique ⟨iy,ey⟩ ⟨it,eq⟩
    · have h : 3/4≤ε := le_of_not_gt u
      exact Or.inr (Or.inr ⟨h,(sharpSaturated ε _ h).mpr le_rfl,fun r hr => (sharpSaturated ε r h).mp hr⟩)

/-- Calibration connects the branch of the actual optimizer to the signed
seventh-degree polynomial in the prior exact switch certificate. -/
theorem polynomialChoice {t : ℝ} (tp : 0<t) (tu : t<1) :
    ∃ x v : ℝ, x∈Set.Ioc (0:ℝ) (1/3) ∧ 2*x=s t*U x ∧ 0≤v ∧ v≤x ∧
    ((0≤P t ∧ v=x) ∨ (P t<0 ∧ W v=3/2-rho t)) ∧
    ∀ ε : ℝ, 0≤ε → (achievable ε (t/63) ↔ 2*ε≤margin (zB v) (zA v) t) := by
  obtain ⟨x,v,ix,eq,vp,vx,branches,_,gate⟩:=optimalDesign tp tu
  have bd : Bₙ t/Bₑ t=3/2-rho t := by
    unfold Bₙ Bₑ rho
    have h : 7-4*t≠0 := by linarith
    field_simp [h]; ring_nf; field_simp [show 7-t*4≠0 by linarith]; ring
  obtain ⟨_,_,neg⟩:=trueBranch t x tp.le tu.le ix.1 ix.2 eq
  rw [bd] at neg
  refine ⟨x,v,ix,eq,vp,vx,?_,gate⟩
  rcases branches with ⟨le,vx⟩|⟨lt,w⟩
  · exact Or.inl ⟨le_of_not_gt (fun h => (not_lt_of_ge le) (neg.mp h)),vx⟩
  · exact Or.inr ⟨neg.mpr lt,w⟩
#print axioms fullPhysical
#print axioms polynomialChoice
end SACQOuter
