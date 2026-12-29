import BoxIndex
import Mathlib.Logic.Equiv.Fin.Basic
open Finset
open scoped BigOperators
namespace TorusBridge
noncomputable section

def lower (N : ℕ) (h : ℤ) : ℤ := max (-(N:ℤ)) (h-N)
def upper (N : ℕ) (h : ℤ) : ℤ := min (N:ℤ) (h+N)
def width (N : ℕ) (h : ℤ) : ℕ := (upper N h + 1 - lower N h).toNat

theorem mem_overlap_rect (N : ℕ) (m k : K) : k ∈ overlap N m ↔
    (k 0 ∈ Icc (lower N (m 0)) (upper N (m 0)) ∧
     k 1 ∈ Icc (lower N (m 1)) (upper N (m 1))) := by
  simp only [overlap, box, mem_filter, mem_Icc, Pi.le_def, Fin.forall_fin_two,
    Pi.sub_apply, lower, upper, max_le_iff, le_min_iff]
  omega

theorem sum_overlap_rect (N : ℕ) (m : K) (F : K → ℝ) :
    ∑ k ∈ overlap N m, F k =
    ∑ i ∈ range (width N (m 0)), ∑ j ∈ range (width N (m 1)),
      F ![lower N (m 0) + (i:ℤ), lower N (m 1) + (j:ℤ)] := by
  let u := Icc (lower N (m 0)) (upper N (m 0))
  let v := Icc (lower N (m 1)) (upper N (m 1))
  calc
    _ = ∑ z ∈ u ×ˢ v, F ![z.1,z.2] := by
      apply Finset.sum_bijective (finTwoArrowEquiv ℤ) (finTwoArrowEquiv ℤ).bijective
      · intro k
        change k ∈ overlap N m ↔ (k 0,k 1) ∈ u ×ˢ v
        rw [Finset.mem_product]
        exact mem_overlap_rect N m k
      · intro k _
        exact congrArg F ((finTwoArrowEquiv ℤ).symm_apply_apply k).symm
    _ = _ := by
      rw [Finset.sum_product]
      simp only [u, v, Int.Icc_eq_finset_map, Finset.sum_map, Function.Embedding.trans_apply,
        Nat.castEmbedding_apply, addLeftEmbedding_apply, width]

theorem energy_gap_linear (a b c : ℝ) (k m : K) :
  en a b c k - en a b c (k-m) =
    (2*(k 0 : ℝ) - (m 0 : ℝ)) * (a*(m 0 : ℝ) + b*(m 1 : ℝ)) +
    (2*(k 1 : ℝ) - (m 1 : ℝ)) * (b*(m 0 : ℝ) + c*(m 1 : ℝ)) := by
  simp only [en, Pi.sub_apply, Int.cast_sub]
  ring

theorem centered_offset (N : ℕ) (h : ℤ) (i : ℕ) (hh : -(N:ℤ) ≤ h ∧ h ≤ (N:ℤ)) :
    2*(lower N h + i)-h = 2*(i:ℤ)-((width N h:ℤ)-1) := by
  simp only [width, upper, lower]
  omega

end
#print axioms mem_overlap_rect
#print axioms sum_overlap_rect
#print axioms energy_gap_linear
#print axioms centered_offset
end TorusBridge

