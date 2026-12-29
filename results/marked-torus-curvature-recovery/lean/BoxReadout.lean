import TorusBridge
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Pi.Interval
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Tactic.Linarith

open scoped BigOperators ComplexConjugate Topology
open UnitAddTorus Finset Filter
namespace TorusBridge
noncomputable section

def box (N : ℕ) : Finset K := Finset.Icc (fun _ => -(N:ℤ)) (fun _ => (N:ℤ))

theorem box_neg (N : ℕ) (k : K) : k ∈ box N ↔ -k ∈ box N := by
  simp only [box, Finset.mem_Icc, Pi.le_def, Pi.neg_apply]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> intro i <;> specialize h₁ i <;> specialize h₂ i <;> omega

def en (a b c : ℝ) (k : K) : ℝ :=
  a * (k 0 : ℝ)^2 + 2*b*(k 0 : ℝ)*(k 1 : ℝ)+c*(k 1 : ℝ)^2

theorem en_even (a b c : ℝ) (k : K) : en a b c (-k) = en a b c k := by
  simp [en]

theorem coeff_real (s : Finset K) (u : K → ℂ) (m : K)
    (hs : ∀ k : K, k ∈ s ↔ -k ∈ s) (hu : ∀ k : K, u (-k) = u k) :
    conj (mFourierCoeff (density s u) m) = mFourierCoeff (density s u) m := by
  rw [density_coeff]
  simp only [map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_bijective (fun k : K => -k) (Equiv.neg K).bijective hs
  intro j _
  apply Finset.sum_bijective (fun k : K => -k) (Equiv.neg K).bijective hs
  intro k _
  rw [hu k, hu j, neg_sub_neg]
  by_cases h : m = k-j <;> simp [h, mul_comm]

def wt (N : ℕ) : ℝ := 1 / ((2:ℝ)*N + 1)

def raw (N : ℕ) (a b c : ℝ) (m : K) (t : ℝ) : ℂ :=
  mFourierCoeff (density (box N) (amp (wt N) (en a b c) t)) m

theorem raw_real (N : ℕ) (a b c : ℝ) (m : K) (t : ℝ) :
    ((raw N a b c m t).re : ℂ) = raw N a b c m t :=
  Complex.conj_eq_iff_re.mp (coeff_real _ _ _ (box_neg N) (by intro k; simp [amp,en_even]))

theorem raw_zero_pos (N : ℕ) (a b c : ℝ) (m : K)
    (hov : ∃ k ∈ box N, ∃ j ∈ box N, m=k-j) : 0 < (raw N a b c m 0).re := by
  rcases hov with ⟨k,hk,j,hj,he⟩
  unfold raw
  rw [real_observable]
  simp only [zero_mul, Real.cos_zero, mul_one]
  apply Finset.sum_pos'
  · intro i _
    exact Finset.sum_nonneg (fun l _ => by split <;> positivity)
  · refine ⟨k,hk,Finset.sum_pos' (fun l _ => by split <;> positivity) ⟨j,hj,?_⟩⟩
    simp only [ite_eq_left he]
    unfold wt
    positivity

theorem norm_germ (N : ℕ) (a b c : ℝ) (m : K)
    (hov : ∃ k ∈ box N, ∃ j ∈ box N, m=k-j) :
    (fun t => ‖raw N a b c m t‖) =ᶠ[𝓝 (0:ℝ)] (fun t => (raw N a b c m t).re) := by
  have hcont : ContinuousAt (fun t => (raw N a b c m t).re) 0 :=
    (observable_deriv _ _ _ _ _).continuousAt
  filter_upwards [hcont.tendsto.eventually_const_lt (raw_zero_pos N a b c m hov)] with t ht
  calc ‖raw N a b c m t‖ = ‖((raw N a b c m t).re : ℂ)‖ := congrArg norm (raw_real _ _ _ _ _ _).symm
    _ = _ := Complex.norm_of_nonneg ht.le

theorem actual_box_norm_curvature (N : ℕ) (a b c : ℝ) (m : K)
    (hov : ∃ k ∈ box N, ∃ j ∈ box N, m=k-j) :
    deriv (deriv (fun t => ‖raw N a b c m t‖)) 0 =
      ∑ k ∈ box N, ∑ j ∈ box N, if m = k-j then
        -((wt N)^2 * (en a b c k - en a b c j)^2) else 0 :=
  (norm_germ N a b c m hov).deriv.deriv_eq.trans (observable_second _ _ _ _)

end
#print axioms box_neg
#print axioms en_even
#print axioms coeff_real
#print axioms raw_real
#print axioms raw_zero_pos
#print axioms norm_germ
#print axioms actual_box_norm_curvature
end TorusBridge

