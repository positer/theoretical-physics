import BoxReadout
import Mathlib.Data.Fin.VecNotation
open Finset UnitAddTorus
open scoped BigOperators

namespace TorusBridge
noncomputable section

def overlap (N : ℕ) (m : K) : Finset K := (box N).filter (fun k => k-m ∈ box N)

theorem pair_reindex (s : Finset K) (F : K → K → ℝ) (m : K) :
    (∑ k ∈ s, ∑ j ∈ s, if m = k-j then F k j else 0)
      = ∑ k ∈ s.filter (fun k => k-m ∈ s), F k (k-m) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  have equiv (j : K) : m = k-j ↔ k-m = j := by constructor <;> intro h <;> abel_nf at * <;> grind
  simp_rw [equiv]
  simp

theorem curvature_overlap (N : ℕ) (a b c : ℝ) (m : K)
    (hov : ∃ k ∈ box N, ∃ j ∈ box N, m=k-j) :
    deriv (deriv (fun t => ‖raw N a b c m t‖)) 0 =
      ∑ k ∈ overlap N m, -((wt N)^2 * (en a b c k - en a b c (k-m))^2) := by
  rw [actual_box_norm_curvature _ _ _ _ _ hov]
  exact pair_reindex _ _ _

theorem overlap_zero (N : ℕ) (a b c : ℝ) (m : K) :
    (raw N a b c m 0).re = (overlap N m).card * (wt N)^2 := by
  unfold raw
  rw [real_observable]
  simp only [zero_mul, Real.cos_zero, mul_one]
  rw [pair_reindex (box N) (fun _ _ => (wt N)^2) m]
  simp [overlap]

theorem raw_mass (N : ℕ) (a b c t : ℝ) :
    raw N a b c 0 t = 1 := by
  rw [←raw_real]
  suffices h : (raw N a b c 0 t).re = 1 by simp [h]
  unfold raw
  rw [real_observable, pair_reindex (box N)
    (fun k j => (wt N)^2 * Real.cos (t*(en a b c k-en a b c j))) 0]
  simp only [sub_zero, sub_self, mul_zero, Real.cos_zero, mul_one, Finset.filter_mem_eq_inter, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
  have hc : (box N).card = (2*N+1)^2 := by
    simp only [box, Pi.card_Icc, Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  rw [hc]
  push_cast
  unfold wt
  field_simp

theorem mode_in_overlap (N : ℕ) (m : K) (h : m ∈ box N) :
    ∃ k ∈ box N, ∃ j ∈ box N, m=k-j := by
  refine ⟨m,h,0,?_,(sub_zero _).symm⟩
  simp [box, Finset.mem_Icc, Pi.le_def]

end
#print axioms pair_reindex
#print axioms curvature_overlap
#print axioms overlap_zero
#print axioms raw_mass
#print axioms mode_in_overlap
end TorusBridge
