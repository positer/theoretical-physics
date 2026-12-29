import Sqrt
import OpBound
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder
namespace TorusExact
open TorusBridge
noncomputable section
/-- Convert (noisy or noiseless) raw moduli curvatures to the stated calibrated units. -/
def calibrate (N : ℕ) (v : Fin 4 → ℝ) (i : Fin 4) :=
  -(3*v i)/((wt N)^2*coeff N i)
theorem calibrate_measured (N : ℕ) (G : Mat) (y : X) :
    calibrate N (reads N G y) = scaled N G y := rfl
theorem calibrate_sub (N : ℕ) (x y : Fin 4 → ℝ) :
    calibrate N (x-y) = calibrate N x - calibrate N y := by
  funext j; simp [calibrate]; ring
theorem noisy_square (N : ℕ) (hn : 1≤N) (G : Mat) (hG : G.PosSemidef) (y : X)
    (meas : Fin 4 → ℝ) (η : ℝ)
    (herr : ∀ i, |calibrate N (meas-reads N G y) i| ≤ η) :
    ‖dec (D0 N) (calibrate N meas)-G*G‖ ≤ (3/(2*D0 N))*η := by
  rw [←dec_measured N hn G hG y,←calibrate_measured,←dec_sub,←calibrate_sub]
  exact dec_op_bound _ (parameter_range N hn).1 _ _ herr
theorem measured_pair (N : ℕ) (hn : 1≤N) (G H : Mat) (hg : G.PosSemidef) (hh : H.PosSemidef)
    (y z : X) (η : ℝ) (herr : ∀ i, |calibrate N (reads N H z-reads N G y) i|≤η) :
    ‖H-G‖ ≤ √(3/(2*D0 N)*η) := by
  have e := noisy_square N hn G hg y (reads N H z) η herr
  rw [calibrate_measured,dec_measured N hn H hh z] at e
  exact (psd_spectral_bounds H G hh hg 0 (by simpa using hh) (by simpa using hg)).1.trans
      (Real.sqrt_le_sqrt e)
theorem measured_pair_floor (N : ℕ) (hn : 1≤N) (G H : Mat) (hg : G.PosSemidef) (hh : H.PosSemidef)
    (y z : X) (η μ : ℝ) (hμ : 0<μ) (fg : (G-μ • (1:Mat)).PosSemidef)
    (fh : (H-μ • (1:Mat)).PosSemidef) (herr : ∀ i, |calibrate N (reads N H z-reads N G y) i|≤η) :
    ‖H-G‖ ≤ (3/(2*D0 N)*η)/(2*μ) := by
  have e := noisy_square N hn G hg y (reads N H z) η herr
  rw [calibrate_measured,dec_measured N hn H hh z] at e
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  exact (psd_spectral_bounds H G hh hg μ fh fg).2.trans e
theorem measured_noisy_sqrt_when_psd (N : ℕ) (hn : 1≤N) (G : Mat) (hg : G.PosSemidef) (y : X)
    (meas : Fin 4 → ℝ) (η : ℝ) (herr : ∀ i, |calibrate N (meas-reads N G y) i| ≤ η)
    (hspd : (dec (D0 N) (calibrate N meas)).PosSemidef) :
    ‖CFC.sqrt (dec (D0 N) (calibrate N meas))-G‖ ≤ √(3/(2*D0 N)*η) := by
  let V := dec (D0 N) (calibrate N meas)
  have hV : (CFC.sqrt V).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V)
  have b := (psd_spectral_bounds (CFC.sqrt V) G hV hg 0 (by simpa using hV) (by simpa using hg)).1
  rw [CFC.sqrt_mul_sqrt_self V hspd.nonneg] at b
  exact b.trans (Real.sqrt_le_sqrt (noisy_square N hn G hg y meas η herr))
end
#print axioms calibrate_measured
#print axioms calibrate_sub
#print axioms noisy_square
#print axioms measured_pair
#print axioms measured_pair_floor
#print axioms measured_noisy_sqrt_when_psd
end TorusExact
