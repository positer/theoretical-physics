import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

open scoped BigOperators ComplexConjugate
open Finset UnitAddTorus MeasureTheory
namespace TorusBridge
noncomputable section
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev K := Fin 2 → ℤ
abbrev X := UnitAddTorus (Fin 2)

def packet (s : Finset K) (u : K → ℂ) (x : X) : ℂ :=
  ∑ k ∈ s, u k * mFourier k x

def density (s : Finset K) (u : K → ℂ) (x : X) : ℂ :=
  (Complex.normSq (packet s u x) : ℂ)

theorem mode_orth (n m : K) :
    (∫ x : X, mFourier n x * conj (mFourier m x)) =
      (if m = n then 1 else 0 : ℂ) := by
  simpa only [mFourierLp, ContinuousMap.inner_toLp] using
    (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin 2)) m n)

theorem density_expand (s : Finset K) (u : K → ℂ) (x : X) :
    density s u x = ∑ k ∈ s, ∑ j ∈ s, (u k * conj (u j)) * mFourier (k-j) x := by
  unfold density packet
  rw [← Complex.mul_conj]
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, sub_eq_add_neg,
    mFourier_add, mFourier_neg]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem density_coeff (s : Finset K) (u : K → ℂ) (m : K) :
    mFourierCoeff (density s u) m =
    ∑ k ∈ s, ∑ j ∈ s, if m = k - j then u k * conj (u j) else 0 := by
  classical
  unfold mFourierCoeff
  simp_rw [density_expand, smul_eq_mul, Finset.mul_sum]
  have hc (k j : K) : Continuous (fun x : X => mFourier (-m) x *
      ((u k * conj (u j)) * mFourier (k-j) x)) :=
    (mFourier (-m)).continuous.mul (continuous_const.mul (mFourier (k-j)).continuous)
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun j _ => (hc k j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_finsetSum _ (fun j _ => (hc k j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = ∫ x : X, (u k * conj (u j)) *
        (mFourier (k-j) x * conj (mFourier m x)) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [mFourier_neg]
      ring
    _ = _ := by rw [integral_const_mul, mode_orth]; split <;> simp_all

def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

theorem phase_gap (x y : ℝ) : phase x * conj (phase y) = phase (x-y) := by
  unfold phase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub]
  ring

def amp (w : ℝ) (E : K → ℝ) (t : ℝ) (k : K) : ℂ := (w : ℂ) * phase (-t * E k)

theorem amp_pair_re (w : ℝ) (E : K → ℝ) (t : ℝ) (k j : K) :
    (amp w E t k * conj (amp w E t j)).re =
       w^2 * Real.cos (t*(E k-E j)) := by
  unfold amp
  rw [map_mul, Complex.conj_ofReal]
  rw [show (w:ℂ) * phase (-t*E k) * ((w : ℂ) * conj (phase (-t*E j))) =
      ((w^2 : ℝ):ℂ) * (phase (-t*E k) * conj (phase (-t*E j))) by push_cast; ring]
  rw [phase_gap, Complex.re_ofReal_mul, phase, Complex.exp_ofReal_mul_I_re,
    show -t*E k - -t*E j = -(t*(E k-E j)) by ring, Real.cos_neg]

theorem real_observable (s : Finset K) (w : ℝ) (E : K → ℝ) (m : K) (t : ℝ) :
    (mFourierCoeff (density s (amp w E t)) m).re =
    ∑ k ∈ s, ∑ j ∈ s, if m = k-j then w^2 * Real.cos (t*(E k-E j)) else 0 := by
  rw [density_coeff]
  simp only [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : m = k-j
  · simpa only [ite_eq_left h] using (amp_pair_re w E t k j)
  · simp only [ite_eq_right h, Complex.zero_re]

def slope (s : Finset K) (w : ℝ) (E : K → ℝ) (m : K) (t : ℝ) : ℝ :=
   ∑ k ∈ s, ∑ j ∈ s, if m = k-j then w^2 * (-Real.sin (t*(E k-E j)) * (E k-E j)) else 0

theorem observable_deriv (s : Finset K) (w : ℝ) (E : K → ℝ) (m : K) (t : ℝ) :
    HasDerivAt (fun t => (mFourierCoeff (density s (amp w E t)) m).re)
      (slope s w E m t) t := by
  simp_rw [real_observable]
  apply HasDerivAt.fun_sum
  intro k _
  apply HasDerivAt.fun_sum
  intro j _
  by_cases h : m = k-j
  · simp only [ite_eq_left h]
    simpa using (((hasDerivAt_id t).mul_const (E k - E j)).cos.const_mul (w^2))
  · simp only [ite_eq_right h]
    exact hasDerivAt_const t 0

theorem slope_deriv_zero (s : Finset K) (w : ℝ) (E : K → ℝ) (m : K) :
    HasDerivAt (slope s w E m)
      (∑ k ∈ s, ∑ j ∈ s, if m = k-j then -(w^2*(E k-E j)^2) else 0) 0 := by
  unfold slope
  apply HasDerivAt.fun_sum
  intro k _
  apply HasDerivAt.fun_sum
  intro j _
  by_cases h : m = k-j
  · simp only [ite_eq_left h]
    convert (((((hasDerivAt_id (0:ℝ)).mul_const (E k-E j)).sin.neg).mul_const (E k-E j)).const_mul (w^2)) using 1 <;> simp [id, Pi.neg_apply]; ring
  · simp only [ite_eq_right h]
    exact hasDerivAt_const 0 0

theorem observable_second (s : Finset K) (w : ℝ) (E : K → ℝ) (m : K) :
    deriv (deriv (fun t => (mFourierCoeff (density s (amp w E t)) m).re)) 0 =
      ∑ k ∈ s, ∑ j ∈ s, if m = k-j then -(w^2*(E k-E j)^2) else 0 := by
  rw [show deriv (fun t => (mFourierCoeff (density s (amp w E t)) m).re) = slope s w E m
    from funext (fun t => (observable_deriv s w E m t).deriv)]
  exact (slope_deriv_zero s w E m).deriv

end
#print axioms mode_orth
#print axioms density_expand
#print axioms density_coeff
#print axioms phase_gap
#print axioms amp_pair_re
#print axioms real_observable
#print axioms observable_deriv
#print axioms slope_deriv_zero
#print axioms observable_second
end TorusBridge

