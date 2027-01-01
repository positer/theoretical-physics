import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
namespace NTag.Qutrit
noncomputable section
open scoped BigOperators ComplexConjugate
abbrev I3 := Fin 3
abbrev Sq := Complex.normSq
def omega : ℂ := ⟨-1/2,Real.sqrt 3/2⟩
def diagPhase : I3 → ℂ := ![1,omega,star omega]
def xmat {r : ℕ} (ψ φ : Matrix I3 (Fin r) ℂ) : Matrix I3 I3 ℂ := ψ * φ.conjTranspose
def tr0 (X : Matrix I3 I3 ℂ) := ∑ i, X i i
def pos (X : Matrix I3 I3 ℂ) := ∑ i, diagPhase i * X i i
def neg (X : Matrix I3 I3 ℂ) := ∑ i, star (diagPhase i) * X i i
def frob {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) : ℝ := ∑ i, ∑ j, Sq (X i j)
def off (X : Matrix I3 I3 ℂ) := ∑ i, ∑ j, if i=j then 0 else Sq (X i j)
def score (X : Matrix I3 I3 ℂ) := Sq (tr0 X) - (Sq (pos X) + off X)/3

theorem xmat_entry {r : ℕ} (ψ φ : Matrix I3 (Fin r) ℂ) (i j) :
    xmat ψ φ i j = ∑ a, ψ i a * star (φ j a) := rfl
theorem phase_unit (i : I3) : Sq (diagPhase i) = 1 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  fin_cases i <;> norm_num [diagPhase, omega,Complex.star_def,Complex.normSq_apply] <;> nlinarith
theorem diag_parseval (X : Matrix I3 I3 ℂ) :
    Sq (tr0 X) + Sq (pos X) + Sq (neg X) = 3 * ∑ i, Sq (X i i) := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  simp [tr0,pos,neg,Fin.sum_univ_three,diagPhase,omega,Complex.star_def,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring_nf
  simp only [h]
  ring

theorem decomposed (X : Matrix I3 I3 ℂ) :
    off X + (∑ i,Sq (X i i)) = frob X := by
  norm_num [frob,off,Fin.sum_univ_three]
  <;> ring

theorem score_eq (X : Matrix I3 I3 ℂ) :
    score X = (10*Sq (tr0 X)-2*Sq (pos X)+Sq (neg X))/9 - frob X/3 := by
  unfold score
  linarith [decomposed X,diag_parseval X]

theorem frob_one (ψ φ : Matrix I3 (Fin 1) ℂ) :
    frob (xmat ψ φ) = frob ψ * frob φ := by
  simp [frob,xmat_entry,Sq,Finset.sum_mul,Finset.mul_sum,Fin.sum_univ_three]
  ring

theorem score_upper1 (X : Matrix I3 I3 ℂ)
    (ht : Sq (tr0 X) ≤ 1) (hF : frob X = 1)
    (hD : Sq (neg X)-2*Sq (pos X) ≤ 8*(1-Sq (tr0 X))) :
    score X ≤ 7/9 := by rw [score_eq]; linarith
theorem score_upper2 (X : Matrix I3 I3 ℂ)
    (ht : Sq (tr0 X) ≤ 1) (hF : Sq (tr0 X) ≤ 2 * frob X)
    (hD : Sq (neg X)-2*Sq (pos X) ≤ 8*(1-Sq (tr0 X))) :
    score X ≤ 17/18 := by rw [score_eq]; linarith
theorem score_upper3 (X : Matrix I3 I3 ℂ)
    (ht : Sq (tr0 X) ≤ 1) (hF : Sq (tr0 X) ≤ 3 * frob X)
    (hD : Sq (neg X)-2*Sq (pos X) ≤ 8*(1-Sq (tr0 X))) :
    score X ≤ 1 := by rw [score_eq]; linarith
end
end NTag.Qutrit
