import Radius
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/- This is the real specialization of the core theorem. The source of the
version-pinned Real.exists_isLUB establishes Dedekind completeness; it is not
a model-specific axiom. Only a separately recorded successful run of THIS
file is evidence that the real adapter has compiled. -/
namespace SACQ
theorem realHasLubs : HasLubs ℝ := by
  intro P hn hu
  let S : Set ℝ := {x | P x}
  obtain ⟨u,hu⟩ := hu
  have hbound : BddAbove S := ⟨u,by intro x hx; exact hu x hx⟩
  obtain ⟨b,hb⟩ := Real.exists_isLUB (s := S) hn hbound
  exact ⟨b,fun x hx => hb.1 hx,fun z hz => hb.2 (by intro x hx; exact hz x hx)⟩

theorem realRadiusIff (h : ℕ) (a σ r : ℝ) (hσ : 0 ≤ σ)
    (q : Fin ((2*h-1)+1) → ℝ) :
    (∃ F : Datum ℝ h → ℝ, ∀ (s : Prior ℝ h) d, consistent q σ s d →
       holdout a s - r ≤ F d ∧ F d ≤ holdout a s + r) ↔
    (∀ (s t : Prior ℝ h), low s = low t →
       probe q s - σ ≤ probe q t + σ → probe q t - σ ≤ probe q s + σ →
       holdout a s - r ≤ holdout a t + r) :=
  rawRadiusIff a σ r q le_refl (fun h₁ h₂ => le_trans h₁ h₂) le_total
    (fun x => (sub_le_self x hσ).trans (le_add_of_nonneg_right hσ)) realHasLubs
#print axioms realHasLubs
#print axioms realRadiusIff
end SACQ
