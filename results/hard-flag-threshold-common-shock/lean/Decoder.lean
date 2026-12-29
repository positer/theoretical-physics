import Inverse
import Grid
open Finset Set MeasureTheory
namespace ARM05.Est
noncomputable section
open ARM05
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Counts are recovered from a real number alone, not from a latent graph.
When the interval does not contain a grid point use an arbitrary default zero. -/
def countAt (n D : ℕ) (x : ℝ) : ℕ :=
  let P := fun b : ℕ => b ≤ n*D ∧ |x-Real.exp (-(b:ℝ)/D)| < Real.exp (-(n:ℝ))/(2*D)
  open Classical in if h : ∃ b, P b then h.choose else 0

theorem countAt_correct (n D b : ℕ) (hD : 0<D) (hb : b ≤ n*D) (x : ℝ)
    (hx : |x-Real.exp (-(b:ℝ)/D)| < Real.exp (-(n:ℝ))/(2*D)) :
    countAt n D x = b := by
  classical
  unfold countAt
  dsimp only
  split
  next h =>
    have hh := h.choose_spec
    exact unique_fit _ _ _ _ _ (by exact_mod_cast hD) (by exact_mod_cast hh.1)
        (by exact_mod_cast hb) hh.2 hx
  next h => exact False.elim (h ⟨b,hb,hx⟩)

/-- A single graph-independent estimator of the whole labelled multiplicity table.
The consistency system is finite on every successful draw; otherwise returns zero. -/
def decode (D : ℕ) (x : Finset V → ℝ) : Finset V → ℕ :=
  let b := fun A => countAt (Fintype.card V) D (x A)
  let P := fun m : Finset V → ℕ => ∀ T : Finset V, (∑ B ∈ T.powerset, m B) + b Tᶜ = b univ
  open Classical in if h : ∃ m, P m then h.choose else fun _ => 0

omit [DecidableEq V] [Fintype E] in
theorem card_touched_le (inc : V → Finset E) (D : ℕ) (hdeg : ∀ i, (inc i).card ≤ D) (A : Finset V) :
    (touched inc A).card ≤ Fintype.card V * D := by
  exact (Finset.card_biUnion_le_card_mul A inc D (fun i _ => hdeg i)).trans
    (Nat.mul_le_mul_right _ (Finset.card_le_univ A))

theorem decode_correct (inc : V → Finset E) (D : ℕ) (hD : 0<D)
    (hdeg : ∀ i, (inc i).card ≤ D) (hne : ∀ e, ∃ i, e ∈ inc i) (x : Finset V → ℝ)
    (h : ∀ A, |x A - Real.exp (-((touched inc A).card:ℝ)/D)|
            < Real.exp (-(Fintype.card V:ℝ))/(2*D)) :
    decode D x = multiplicity inc := by
  classical
  have ch (A : Finset V) : countAt (Fintype.card V) D (x A) = (touched inc A).card :=
    countAt_correct _ _ _ hD (card_touched_le inc D hdeg A) _ (h A)
  have hfit (T : Finset V) : (∑ B ∈ T.powerset, multiplicity inc B) +
      countAt (Fintype.card V) D (x Tᶜ) = countAt (Fintype.card V) D (x univ) := by
    rw [ch,ch,hits_total inc hne]; exact sum_add_hits inc T
  unfold decode
  dsimp only
  split
  next h' =>
    funext T
    apply zeta_injective _ _ _ T
    intro U
    have h1 := h'.choose_spec U
    have h2 := hfit U
    exact Nat.add_right_cancel (h1.trans h2.symm)
  next h' => exact (h' ⟨multiplicity inc,hfit⟩).elim

#print axioms countAt_correct
#print axioms card_touched_le
#print axioms decode_correct
end
end ARM05.Est
