import Empirical
import Tails
open Finset Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace ARM05.Physical
noncomputable section
open ARM05.Est Classical

private def family (k : ℕ) := (univ : Finset (Fin (2*k+1))).powersetCard (k+1)
private theorem family_ne (k : ℕ) : (family k).Nonempty := by
  apply powersetCard_nonempty.mpr
  simp only [card_univ,Fintype.card_fin]; omega
private def peak {I : Type*} (S : Finset I) (a : I → ℝ) :=
  if h : S.Nonempty then S.sup' h a else 0

/-- The (k+1)th order statistic of 2k+1 observations, as the least maximum
of a subset of k+1 positions. Ties and repeated values retain multiplicity. -/
def middle {k : ℕ} (a : Fin (2*k+1) → ℝ) : ℝ :=
  (family k).inf' (family_ne k) (fun S => peak S a)

theorem middle_robust {k : ℕ} (a : Fin (2*k+1) → ℝ) (m u : ℝ)
    (h : (univ.filter (fun i => u ≤ |a i - m|)).card ≤ k) :
    |middle a - m| < u := by
  classical
  let G := univ.filter (fun i => |a i - m| < u)
  have hg : k+1 ≤ G.card := by
    have hc := (univ : Finset (Fin (2*k+1))).card_filter_add_card_filter_not
      (fun i => u ≤ |a i - m|)
    simp only [not_le, card_univ,Fintype.card_fin] at hc
    dsimp [G]; omega
  apply abs_lt.mpr
  constructor
  · suffices hh : m-u < middle a by linarith
    unfold middle; rw [Finset.lt_inf'_iff]
    intro S hS
    have hs := (mem_powersetCard.mp hS).2
    obtain ⟨i,hi⟩ := inter_nonempty_of_card_lt_card_add_card
      (subset_univ S) (subset_univ G) (by simp only [card_univ,Fintype.card_fin]; omega)
    have hiS := (mem_inter.mp hi).1
    have hiG := (mem_filter.mp (mem_inter.mp hi).2).2
    have hnon : S.Nonempty := ⟨i,hiS⟩
    rw [peak,dif_pos hnon]
    exact lt_of_lt_of_le (by have := (abs_lt.mp hiG).1; linarith : m-u < a i)
      (Finset.le_sup' a hiS)
  · suffices hh : middle a < m+u by linarith
    obtain ⟨S,hSG,hS⟩ := exists_subset_card_eq hg
    have hpos : S.Nonempty := card_pos.mp (by omega)
    unfold middle; rw [Finset.inf'_lt_iff]
    refine ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hS⟩,?_⟩
    rw [peak,dif_pos hpos]
    rw [Finset.sup'_lt_iff]
    intro i hi
    have hgood := (mem_filter.mp (hSG hi)).2
    have := (abs_lt.mp hgood).2
    linarith

theorem bad_sum {X : Type*} (s : Set X) {K : ℕ} (w : Fin K → X) :
    (∑ i, ARM05.bit s (w i)) = ((univ.filter (fun i => w i ∈ s)).card : ℝ) := by
  classical
  simp [ARM05.bit, Set.indicator, Finset.sum_boole]

/-- A bound for the actual odd-block median, with arbitrary ties. No independence of
features is needed; the block law alone is repeated independently. -/
theorem middle_risk {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (est : X → ℝ) (m u : ℝ) (k : ℕ)
    (hs : MeasurableSet {x | u ≤ |est x - m|})
    (hp : ν.real {x | u ≤ |est x - m|} ≤ 1/8) :
    (Measure.pi (fun _ : Fin (2*k+1) => ν)).real
      {w | u ≤ |middle (fun j => est (w j)) - m|} ≤
    Real.exp (-9 * ((2*k+1 : ℕ) : ℝ) / 32) := by
  classical
  let K := 2*k+1
  let s := {x | u ≤ |est x - m|}
  have hK : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by dsimp [K]; omega)
  have hsub : {w : Fin K → X | u ≤ |middle (fun j => est (w j)) - m|} ⊆
      {w | (3/8:ℝ)*K ≤ ∑ j, (ARM05.bit s (w j) - ν.real s)} := by
    intro w hw
    have hc : k < (univ.filter (fun j => w j ∈ s)).card := by
      by_contra! h
      exact (not_le.mpr (middle_robust _ m u h)) hw
    have hcount : (K:ℝ)/2 ≤ ((univ.filter (fun j => w j ∈ s)).card : ℝ) := by
      have hnat : K ≤ 2*(univ.filter (fun j => w j ∈ s)).card := by dsimp [K]; exact (show 2*k+1 ≤ 2*(univ.filter (fun j => w j ∈ s)).card by omega)
      have hr : (K:ℝ) ≤ 2*((univ.filter (fun j => w j ∈ s)).card : ℝ) := by exact_mod_cast hnat
      linarith
    change (3/8:ℝ)*K ≤ _
    rw [Finset.sum_sub_distrib, bad_sum,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hp' : ν.real s ≤ 1/8 := hp
    nlinarith [mul_nonneg hK.le (sub_nonneg.mpr hp')]
  have ht := ARM05.shot_upper_tail ν s hs K ((3/8:ℝ)*K) (by positivity)
  calc
    _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := ht
    _ = _ := by congr 1; change -((3/8:ℝ)*K)^2 / (2*((K:ℝ)/4)) = -9*(K:ℝ)/32
                field_simp; ring

#print axioms middle_robust
#print axioms bad_sum
#print axioms middle_risk
end
end ARM05.Physical
