import Sampling
open Set Finset MeasureTheory
open scoped ENNReal BigOperators
namespace ARM05.Est
noncomputable section
open ARM05
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Mean frequency of the event in N independent snapshots. -/
def freq (s : Set Ω) {N : ℕ} (w : Fin N → Ω) : ℝ := (∑ i, bit s (w i)) / N

theorem centered_freq (μ : Measure Ω) (s : Set Ω) {N : ℕ} (hN : 0 < N) (w : Fin N → Ω) :
    (∑ i, (bit s (w i) - μ.real s)) = N * (freq s w - μ.real s) := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [sum_sub_distrib]; simp [freq]; field_simp

theorem compl_center (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Set Ω)
    (hs : MeasurableSet s) (z : Ω) :
    bit sᶜ z - μ.real sᶜ = -(bit s z - μ.real s) := by
  rw [measureReal_compl hs,probReal_univ]
  by_cases hz : z ∈ s <;> simp [bit, hz]

theorem freq_two_tail (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Set Ω) (hs : MeasurableSet s)
    {N : ℕ} (hN : 0 < N) (u : ℝ) (hu : 0 ≤ u) :
    (Measure.pi (fun _ : Fin N => μ)).real {w | u ≤ |freq s w - μ.real s|}
    ≤ 2 * Real.exp (-2*(N:ℝ)*u^2) := by
  let up (a : Set Ω) := {w : Fin N → Ω | (N:ℝ)*u ≤ ∑ i, (bit a (w i) - μ.real a)}
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hside (a : Set Ω) (ha : MeasurableSet a) :
      (Measure.pi (fun _ : Fin N => μ)).real (up a) ≤ Real.exp (-2*(N:ℝ)*u^2) := by
    have hp := shot_upper_tail μ a ha N ((N:ℝ)*u) (mul_nonneg hn.le hu)
    have hz : -((N:ℝ)*u)^2/(2*((N:ℝ)/4)) = -2*(N:ℝ)*u^2 := by field_simp; ring
    simpa only [up,hz] using hp
  have hsub : {w : Fin N → Ω | u ≤ |freq s w - μ.real s|} ⊆ up s ∪ up sᶜ := by
    intro w hw
    change u ≤ |freq s w - μ.real s| at hw
    rw [le_abs] at hw
    rcases hw with h | h
    · left; change (N:ℝ)*u ≤ ∑ i, (bit s (w i) - μ.real s)
      rw [centered_freq μ s hN w]
      exact mul_le_mul_of_nonneg_left h hn.le
    · right; change (N:ℝ)*u ≤ ∑ i, (bit sᶜ (w i) - μ.real sᶜ)
      simp only [compl_center μ s hs, Finset.sum_neg_distrib, centered_freq μ s hN w]
      nlinarith [mul_nonneg hn.le (show 0 ≤ -(freq s w - μ.real s) - u by linarith)]
  calc
    _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith [hside s hs,hside sᶜ hs.compl]

#print axioms centered_freq
#print axioms compl_center
#print axioms freq_two_tail
end
end ARM05.Est
