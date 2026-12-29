import FourModes
open Finset UnitAddTorus Matrix
open scoped BigOperators
namespace TorusExact
noncomputable section
open TorusBridge

/-- The actual quadratic Fourier multiplier for a marked inverse metric. -/
def matEnergy (G : Matrix (Fin 2) (Fin 2) ℝ) (k : K) : ℝ :=
  dotProduct (fun i => (k i:ℝ)) (G.mulVec (fun i => (k i:ℝ)))

theorem matEnergy_eq (G : Matrix (Fin 2) (Fin 2) ℝ) (hG : G.PosSemidef) :
    matEnergy G = en (G 0 0) (G 0 1) (G 1 1) := by
  have sg : G 1 0 = G 0 1 := by simpa using hG.isHermitian.apply (0 : Fin 2) 1
  funext k
  simp only [matEnergy, en, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sg]
  ring

/-- Raw data: four second derivatives of spatial Fourier coefficient moduli
of the actual probability density translated by the arbitrary center y.
The kinetic energy is defined by dotProduct and Matrix.mulVec, not supplied
as four scalars to be inverted. -/
def reads (N : ℕ) (G : Matrix (Fin 2) (Fin 2) ℝ) (y : X) (j : Fin 4) : ℝ :=
  deriv (deriv (fun t => ‖mFourierCoeff
    (fun x : X => density (box N) (amp (wt N) (matEnergy G) t) (x-y)) (probe j)‖)) 0

theorem measured_psd_iff (N : ℕ) (hN : 1 ≤ N)
    (G H : Matrix (Fin 2) (Fin 2) ℝ) (hG : G.PosSemidef) (hH : H.PosSemidef)
    (y z : X) : reads N G y = reads N H z ↔ G = H := by
  constructor
  · intro e
    apply metric_from_measured_density N hN G H hG hH y z
    intro j
    simpa only [reads,matEnergy_eq G hG,matEnergy_eq H hH,obs] using congrFun e j
  · rintro rfl
    funext j
    simp only [reads, translated_modulus]

/-- Unit mass for every time, also for singular PSD G and any center. -/
theorem translated_matrix_mass (N : ℕ) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (hG : G.PosSemidef) (y : X) (t : ℝ) :
    mFourierCoeff
      (fun x : X => density (box N) (amp (wt N) (matEnergy G) t) (x-y)) 0 = 1 := by
  rw [matEnergy_eq G hG, translated_coeff]
  change mFourier (-(0:K)) y * raw N (G 0 0) (G 0 1) (G 1 1) 0 t = 1
  simp [raw_mass, UnitAddTorus.mFourier_zero]

end
#print axioms matEnergy_eq
#print axioms measured_psd_iff
#print axioms translated_matrix_mass
end TorusExact
