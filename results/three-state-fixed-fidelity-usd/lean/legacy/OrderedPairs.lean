import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Ring

/- Real Hilbert coordinates suffice for this exact common-real Gram operator; no
   assertion here identifies its bottom eigenvalue with a POVM probability. -/
namespace Nielsen.Pairs
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def entry (a s : ℝ) (i k : ι) := (if k = i then a else 0) + s
def row (X : ι → ι → ℝ) (i : ι) := ∑ j, X i j
def col (X : ι → ι → ℝ) (j : ι) := ∑ i, X i j
def total (X : ι → ι → ℝ) := ∑ i, row X i
def off (X : ι → ι → ℝ) (i j : ι) := if i = j then 0 else X i j

def gramAct (a s : ℝ) (X : ι → ι → ℝ) (i j : ι) :=
  ∑ k, ∑ l, (entry a s i k * entry a s j l) * X k l

theorem evalOne (a s : ℝ) (x : ι → ℝ) (i : ι) :
    (∑ k, entry a s i k * x k) = a*x i + s*∑ k, x k := by
  classical
  simp [entry, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ite_mul]

theorem fullAction (a s : ℝ) (X : ι → ι → ℝ) (i j : ι) :
    gramAct a s X i j = a^2 * X i j + a*s*(row X i + col X j) + s^2*total X := by
  classical
  unfold gramAct
  simp_rw [mul_assoc, ← Finset.mul_sum, evalOne]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold row col total row
  ring

theorem colSumEq (X : ι → ι → ℝ) : (∑ j, col X j) = total X := by
  unfold col total row
  exact Finset.sum_comm

theorem row_off (X : ι → ι → ℝ) (i : ι) :
    row (off X) i = row X i - X i i := by
  classical
  have h := Finset.sum_erase_add (Finset.univ : Finset ι) (fun j => X i j) (Finset.mem_univ i)
  unfold row off
  rw [← Finset.sum_erase_add (Finset.univ : Finset ι)
       (fun j => if i=j then (0:ℝ) else X i j) (Finset.mem_univ i)]
  simp only [ite_true, add_zero]
  rw [Finset.sum_congr rfl (g := fun j => X i j) (fun j hj => if_neg (Ne.symm (Finset.ne_of_mem_erase hj)))]
  linarith

theorem col_off (X : ι → ι → ℝ) (j : ι) :
    col (off X) j = col X j - X j j := by
  classical
  have h := Finset.sum_erase_add (Finset.univ : Finset ι) (fun i => X i j) (Finset.mem_univ j)
  unfold col off
  rw [← Finset.sum_erase_add (Finset.univ : Finset ι)
       (fun i => if i=j then (0:ℝ) else X i j) (Finset.mem_univ j)]
  simp only [ite_true, add_zero]
  rw [Finset.sum_congr rfl (g := fun i => X i j) (fun i hi => if_neg (Finset.ne_of_mem_erase hi))]
  linarith

def shaped (b c : ℝ) (u : ι → ℝ) := off (fun i j => b*u i+c*u j)

theorem shaped_marginals (b c : ℝ) (u : ι → ℝ) (hu : ∑ i, u i = 0) :
    (∀ i, row (shaped b c u) i = (((Fintype.card ι:ℝ)-1)*b-c)*u i) ∧
    (∀ j, col (shaped b c u) j = (((Fintype.card ι:ℝ)-1)*c-b)*u j) := by
  classical
  constructor
  · intro i
    rw [shaped, row_off, row, Finset.sum_add_distrib]
    simp [← Finset.mul_sum, hu]; ring
  · intro j
    rw [shaped, col_off, col, Finset.sum_add_distrib]
    simp [← Finset.mul_sum, hu]; ring

theorem shaped_zero_total (b c : ℝ) (u : ι → ℝ) (hu : ∑ i, u i = 0) :
    total (shaped b c u) = 0 := by
  unfold total
  simp_rw [(shaped_marginals b c u hu).1]
  rw [← Finset.mul_sum, hu, mul_zero]

theorem symmetric_eigen (a s : ℝ) (u : ι → ℝ) (hu : ∑ i, u i = 0) (i j : ι) (hij : i ≠ j) :
    gramAct a s (shaped 1 1 u) i j =
      (a^2+a*s*((Fintype.card ι:ℝ)-2))*shaped 1 1 u i j := by
  rw [fullAction, (shaped_marginals 1 1 u hu).1, (shaped_marginals 1 1 u hu).2,
    shaped_zero_total 1 1 u hu]
  simp [shaped,off,hij]; ring

theorem antisymmetric_eigen (a s : ℝ) (u : ι → ℝ) (hu : ∑ i, u i = 0) (i j : ι) (hij : i ≠ j) :
    gramAct a s (shaped 1 (-1) u) i j =
      (a^2+a*s*(Fintype.card ι:ℝ))*shaped 1 (-1) u i j := by
  rw [fullAction, (shaped_marginals 1 (-1) u hu).1, (shaped_marginals 1 (-1) u hu).2,
    shaped_zero_total 1 (-1) u hu]
  simp [shaped,off,hij]; ring

theorem zero_marginals_eigen (a s : ℝ) (X : ι → ι → ℝ)
    (hr : ∀ i, row X i = 0) (hc : ∀ j, col X j = 0) (i j : ι) :
    gramAct a s X i j = a^2 * X i j := by
  rw [fullAction]; simp [total, hr, hc]

def onesOff : ι → ι → ℝ := off (fun _ _ => 1)

theorem constant_eigen (s : ℝ) (i j : ι) (hij : i ≠ j) :
  gramAct (1-s) s onesOff i j =
    1+2*((Fintype.card ι:ℝ)-2)*s+((Fintype.card ι:ℝ)^2-3*(Fintype.card ι:ℝ)+3)*s^2 := by
  rw [fullAction]
  have hr (k : ι) : row (onesOff : ι → ι → ℝ) k = (Fintype.card ι:ℝ)-1 := by
    rw [onesOff, row_off]; simp [row]
  have hc (k : ι) : col (onesOff : ι → ι → ℝ) k = (Fintype.card ι:ℝ)-1 := by
    rw [onesOff, col_off]; simp [col]
  simp only [hr, hc, total, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [onesOff,off,hij]
  ring

#print axioms fullAction
#print axioms constant_eigen
#print axioms symmetric_eigen
#print axioms antisymmetric_eigen
#print axioms zero_marginals_eigen
end Nielsen.Pairs

namespace Nielsen.Pairs
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The following formulas avoid division entirely; if N≥3, the common scalar is positive. -/
def scale (n : ℝ) := 2*n*(n-1)*(n-2)
def cpart (X : ι → ι → ℝ) := 2*((Fintype.card ι:ℝ)-2)*total X
def upart (X : ι → ι → ℝ) (i : ι) :=
  ((Fintype.card ι:ℝ)-1)*((Fintype.card ι:ℝ)*(row X i+col X i)-2*total X)
def vpart (X : ι → ι → ℝ) (i : ι) :=
  ((Fintype.card ι:ℝ)-1)*((Fintype.card ι:ℝ)-2)*(row X i-col X i)
def residue (X : ι → ι → ℝ) (i j : ι) :=
  scale (Fintype.card ι) * X i j - cpart X*onesOff i j -
      shaped 1 1 (upart X) i j - shaped 1 (-1) (vpart X) i j

theorem hidden_means (X : ι → ι → ℝ) :
    (∑ i, upart X i)=0 ∧ (∑ i, vpart X i)=0 := by
  have hr : (∑ i, row X i)=total X := rfl
  have hc := colSumEq X
  constructor
  · unfold upart
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hr, hc]
    ring
  · unfold vpart
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, hr, hc, sub_self, mul_zero]

theorem all_four_span (X : ι → ι → ℝ) (hN : 3 ≤ Fintype.card ι) :
    0 < scale (Fintype.card ι) ∧ (∑ i, upart X i)=0 ∧ (∑ i, vpart X i)=0 ∧
    (∀ i, row (residue X) i=0) ∧ (∀ i, col (residue X) i=0) ∧
    (∀ i j, scale (Fintype.card ι)*X i j = cpart X*onesOff i j +
      shaped 1 1 (upart X) i j + shaped 1 (-1) (vpart X) i j + residue X i j) := by
  classical
  obtain ⟨hu,hv⟩ := hidden_means X
  have hpos : (3:ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
  have r1 (i : ι) : row (onesOff : ι → ι → ℝ) i = (Fintype.card ι:ℝ)-1 := by
    rw [onesOff, row_off]; simp [row]
  have c1 (i : ι) : col (onesOff : ι → ι → ℝ) i = (Fintype.card ι:ℝ)-1 := by
    rw [onesOff, col_off]; simp [col]
  obtain ⟨ru,cu⟩ := shaped_marginals 1 1 (upart X) hu
  obtain ⟨rv,cv⟩ := shaped_marginals 1 (-1) (vpart X) hv
  have H₁ : (0:ℝ) < Fintype.card ι - 1 := by linarith
  have H₂ : (0:ℝ) < Fintype.card ι - 2 := by linarith
  have H₀ : (0:ℝ) < Fintype.card ι := by linarith
  refine ⟨by unfold scale; positivity,hu,hv,?_,?_,?_⟩
  · intro i
    change (∑ j, (scale (Fintype.card ι)*X i j - cpart X*onesOff i j -
          shaped 1 1 (upart X) i j - shaped 1 (-1) (vpart X) i j)) = 0
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    change scale _*row X i - cpart X*row onesOff i -
      row (shaped 1 1 (upart X)) i - row (shaped 1 (-1) (vpart X)) i = 0
    rw [r1,ru,rv]
    unfold cpart upart vpart scale
    ring
  · intro i
    change (∑ j, (scale (Fintype.card ι)*X j i - cpart X*onesOff j i -
          shaped 1 1 (upart X) j i - shaped 1 (-1) (vpart X) j i)) = 0
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    change scale _*col X i - cpart X*col onesOff i -
      col (shaped 1 1 (upart X)) i - col (shaped 1 (-1) (vpart X)) i = 0
    rw [c1,cu,cv]
    unfold cpart upart vpart scale
    ring
  · intro i j; unfold residue; ring

#print axioms hidden_means
#print axioms all_four_span
end Nielsen.Pairs
