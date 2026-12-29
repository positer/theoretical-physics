import Stability
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder
namespace TorusExact
open TorusBridge
noncomputable section
theorem dec_hermitian (D : ℝ) (v : Fin 4 → ℝ) : (dec D v).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem buffered_psd (A T : Mat) (hA : A.IsHermitian) (hT : T.PosSemidef) (δ : ℝ)
    (herr : ‖A-T‖≤δ) : (A+δ • (1:Mat)).PosSemidef := by
  let U := star hA.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ Mat U
  let d := hA.eigenvalues
  have eg : φ A = diagonal d := hA.conjStarAlgAut_star_eigenvectorUnitary
  have mt := unitary_conj_psd U T hT
  have h : ∀ i, 0≤d i+δ := by
    intro i
    have hi := diag_l2_bound (φ (A-T)) i
    rw [unitary_conj_norm U (A-T)] at hi
    have lo := (abs_le.mp (hi.trans herr)).1
    rw [map_sub,eg,Matrix.sub_apply,Matrix.diagonal_apply_eq] at lo
    have n : 0≤φ T i i := mt.diag_nonneg
    linarith
  have p : (φ (A+δ • (1:Mat))).PosSemidef := by
    rw [map_add,map_smul,map_one,eg]
    have e : diagonal d+δ • (1:Mat) = diagonal (fun i => d i+δ) := by
      ext i j; by_cases hij : i=j <;> simp [hij]
    rw [e,Matrix.posSemidef_diagonal_iff]; exact h
  have back : (φ.symm (φ (A+δ • (1:Mat)))).PosSemidef :=
    p.mul_mul_conjTranspose_same ((star U):Mat)
  simpa using back
/-- A deterministic reconstruction defined for every real four-vector, not just in-cone noisy decodes. -/
def bufferedEstimator (N : ℕ) (meas : Fin 4 → ℝ) (η : ℝ) : Mat :=
  CFC.sqrt (dec (D0 N) (calibrate N meas) + (3/(2*D0 N)*η) • (1:Mat))
theorem buffered_reconstruction (N : ℕ) (hn : 1≤N) (G : Mat) (hg : G.PosSemidef) (y : X)
    (meas : Fin 4 → ℝ) (η : ℝ) (herr : ∀ i, |calibrate N (meas-reads N G y) i|≤η) :
    (bufferedEstimator N meas η).PosSemidef ∧
    ‖bufferedEstimator N meas η-G‖ ≤ √(2*(3/(2*D0 N)*η)) := by
  let D := D0 N
  let δ := 3/(2*D)*η
  let A := dec D (calibrate N meas)
  have e : ‖A-G*G‖≤δ := noisy_square N hn G hg y meas η herr
  have dpos := (norm_nonneg (A-G*G)).trans e
  have ht : (G*G).PosSemidef := by simpa only [sq] using hg.pow 2
  have ps := buffered_psd A (G*G) (dec_hermitian _ _) ht δ e
  let Q := A+δ • (1:Mat)
  have hQ : (CFC.sqrt Q).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have b := (psd_spectral_bounds (CFC.sqrt Q) G hQ hg 0 (by simpa using hQ) (by simpa using hg)).1
  rw [CFC.sqrt_mul_sqrt_self Q ps.nonneg] at b
  have bound : ‖Q-G*G‖≤2*δ := by
    have r : Q-G*G=(A-G*G)+δ • (1:Mat) := by dsimp [Q]; abel
    rw [r]
    calc _ ≤ ‖A-G*G‖+‖δ • (1:Mat)‖ := norm_add_le _ _
         _ ≤ 2*δ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg dpos,norm_one,mul_one]; linarith only [e]
  exact ⟨hQ,b.trans (Real.sqrt_le_sqrt bound)⟩
end
#print axioms dec_hermitian
#print axioms buffered_psd
#print axioms buffered_reconstruction
end TorusExact
