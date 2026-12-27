import Measurement

namespace Nielsen.Discriminate
open Matrix
open scoped ComplexOrder Matrix
variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
def bit (p : ι → ℝ) (b : ι) : Matrix ι ι ℂ := diagonal (fun i => if i=b then (p b : ℂ) else 0)

theorem bit_sum (p : ι → ℝ) : (∑ b, bit p b) = diagonal (fun i => (p i : ℂ)) := by
  classical
  ext i j; by_cases h : i=j
  · subst j; simp [bit,Matrix.sum_apply]
  · simp [bit,Matrix.sum_apply,h]

/-- The conclusive outcome for b has the claimed Born probability on b,
zero Born probability on every other input. The inconclusive effect is explicit. -/
def Achieves (Q : Matrix α ι ℂ) (p : ι → ℝ) : Prop :=
  ∃ (E : ι → Matrix α α ℂ) (E₀ : Matrix α α ℂ),
    (∀ b, (E b).PosSemidef) ∧ E₀.PosSemidef ∧ (∑ b, E b)+E₀=1 ∧
    ∀ b j, star (Q.col j) ⬝ᵥ (E b *ᵥ Q.col j) = if j=b then (p b : ℂ) else 0

theorem physical_iff (Q : Matrix α ι ℂ) (p : ι → ℝ) (hp : ∀ b, 0 ≤ p b)
    (hG : IsUnit (Qᴴ*Q).det) :
    Achieves Q p ↔ (Qᴴ*Q - diagonal (fun i => (p i : ℂ))).PosSemidef := by
  classical
  have hentry (E : Matrix α α ℂ) (i j : ι) :
      (Qᴴ*E*Q) i j = star (Q.col i) ⬝ᵥ (E *ᵥ Q.col j) := by
    rw [Matrix.mul_assoc]; rfl
  rw [← bit_sum]
  constructor
  · rintro ⟨E,E₀,hpE,hpE₀,hsum,hborn⟩
    apply Nielsen.Measure.necessary Q (bit p) E E₀ hsum hpE₀
    intro b
    have hk (j : ι) (h : j ≠ b) : E b *ᵥ Q.col j = 0 :=
      (hpE b).dotProduct_mulVec_zero_iff.mp (by simpa [h] using hborn b j)
    ext i j
    rw [hentry]
    by_cases hij : i=j
    · subst j; simpa [bit] using hborn b i
    · rw [show bit p b i j=0 by simp [bit,hij]]
      by_cases hj : j=b
      · subst j
        rw [← (hpE b).isHermitian.star_dotProduct_mulVec_comm (Q.col b) (Q.col i),
          hk i hij, dotProduct_zero, star_zero]
      · rw [hk j hj, dotProduct_zero]
  · intro hR
    have hd (b : ι) : (bit p b).PosSemidef := by
      apply Matrix.PosSemidef.diagonal
      intro i
      by_cases H : i=b
      · simp [H, hp]
      · simp [H]
    obtain ⟨E,E₀,hE,hE₀,hs,hc⟩ := Nielsen.Measure.realize Q hG (bit p) hd hR
    refine ⟨E,E₀,hE,hE₀,hs,?_⟩
    intro b j
    rw [← hentry, hc]
    simp [bit]

#print axioms physical_iff
end Nielsen.Discriminate
