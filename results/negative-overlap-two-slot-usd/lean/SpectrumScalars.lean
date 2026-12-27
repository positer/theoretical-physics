import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Matrix.PosDef

/- Exact scalar component of the four-sector spectrum. n counts the parent states.
   The four polynomials arise from the matrix action in OrderedPairs.lean. -/
namespace Nielsen.Review

def constantSector (n s : ℝ) := 1 + 2*(n-2)*s + (n^2-3*n+3)*s^2
def plusSector (n s : ℝ) := (1-s)^2 + (1-s)*s*(n-2)
def minusSector (n s : ℝ) := (1-s)*(1+(n-1)*s)
def zeroSector (s : ℝ) := (1-s)^2
noncomputable def switch (n : ℝ) := -(n-2)/(n^2-2*n+2)

theorem difference (n s : ℝ) :
  constantSector n s - minusSector n s = s*((n-2)+(n^2-2*n+2)*s) := by
  unfold constantSector minusSector; ring

theorem other_sectors (n s : ℝ) (hn : 3 ≤ n) (hs : s < 0) :
    minusSector n s < plusSector n s ∧ minusSector n s < zeroSector s := by
  have hprod : 0 < (1-s)*(-s) := mul_pos (by linarith) (by linarith)
  have hp : 0 < n*((1-s)*(-s)) := mul_pos (by linarith) hprod
  unfold minusSector plusSector zeroSector
  constructor <;> nlinarith only [hp,hprod]

theorem switch_interior (n : ℝ) (hn : 3 ≤ n) :
    -(1/(n-1)) < switch n ∧ switch n < 0 := by
  have hd : 0 < n^2-2*n+2 := by nlinarith [sq_nonneg (n-1)]
  have h1 : 0 < n-1 := by linarith
  unfold switch
  constructor
  · apply (lt_div_iff₀ hd).2
    field_simp [ne_of_gt h1]
    nlinarith
  · exact div_neg_of_neg_of_pos (by linarith) hd

theorem sign_switch (n s : ℝ) (hn : 3 ≤ n) (hs : s < 0) :
    (if s ≤ switch n then minusSector n s else constantSector n s) =
      min (constantSector n s) (min (minusSector n s) (min (plusSector n s) (zeroSector s))) := by
  have hd : 0 < n^2-2*n+2 := by nlinarith [sq_nonneg (n-1)]
  have ⟨h1,h2⟩ := other_sectors n s hn hs
  rw [min_eq_left (le_min h1.le h2.le)]
  split_ifs with h
  · apply (min_eq_right _).symm
    have hb := (le_div_iff₀ hd).1 h
    have hp : 0 ≤ s*((n-2)+(n^2-2*n+2)*s) :=
      mul_nonneg_of_nonpos_of_nonpos hs.le (by nlinarith only [hb])
    linarith only [difference n s, hp]
  · apply (min_eq_left _).symm
    have hb := (div_lt_iff₀ hd).1 (lt_of_not_ge h)
    have hp : s*((n-2)+(n^2-2*n+2)*s) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hs.le (by nlinarith only [hb])
    linarith only [difference n s, hp]

#print axioms difference
#print axioms other_sectors
#print axioms switch_interior
#print axioms sign_switch
end Nielsen.Review
