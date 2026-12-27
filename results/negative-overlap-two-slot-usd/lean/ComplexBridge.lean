import RealKernel
import Physical

namespace Nielsen.Bridge
open Matrix
open scoped Matrix ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev cm (A : Matrix ι ι ℝ) : Matrix ι ι ℂ := A.map Complex.ofReal
theorem cm_mul (A B : Matrix ι ι ℝ) : cm (A*B) = cm A*cm B := Matrix.map_mul (f:=Complex.ofRealHom)
theorem cm_adj (A : Matrix ι ι ℝ) : cm Aᴴ = (cm A)ᴴ := by
  ext i j; simp [cm,Matrix.conjTranspose_apply]
theorem cm_diag (x : ι → ℝ) : cm (diagonal x) = diagonal (fun i => (x i : ℂ)) := by
  ext i j; by_cases h : i=j <;> simp [cm,diagonal,h]
theorem cm_psd (A : Matrix ι ι ℝ) (h : A.PosSemidef) : (cm A).PosSemidef := by
  let U : Matrix ι ι ℝ := h.1.eigenvectorUnitary
  have hm : A= U * diagonal h.1.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h.1.spectral_theorem
  have hd : (diagonal (fun i => (h.1.eigenvalues i : ℂ))).PosSemidef := by
    apply Matrix.PosSemidef.diagonal; intro i; change (0:ℂ) ≤ (h.1.eigenvalues i:ℂ); exact_mod_cast h.eigenvalues_nonneg i
  have e : cm A = (cm U) * diagonal (fun i => (h.1.eigenvalues i : ℂ)) * (cm U)ᴴ := by
    calc
      _ = cm (U * diagonal h.1.eigenvalues * Uᴴ) := congrArg cm hm
      _ = _ := by rw [cm_mul,cm_mul,cm_adj, cm_diag]
  rw [e]; exact hd.mul_mul_conjTranspose_same (cm U)

theorem cm_quad (A : Matrix ι ι ℝ) (x : ι → ℝ) :
 star (fun i => (x i : ℂ)) ⬝ᵥ ((cm A) *ᵥ (fun i => (x i : ℂ))) =
 ((x ⬝ᵥ A *ᵥ x : ℝ) : ℂ) := by
  simp [Matrix.mulVec, dotProduct,cm,Complex.ofReal_sum]

theorem restrict_q (A : Matrix ι ι ℝ) (h : (cm A).PosSemidef) (x : ι → ℝ) :
    0 ≤ x ⬝ᵥ A *ᵥ x := by
  have H := h.dotProduct_mulVec_nonneg (fun i => (x i : ℂ))
  rw [cm_quad] at H
  exact_mod_cast H

theorem cm_det_unit (A : Matrix ι ι ℝ) (h : A.PosDef) : IsUnit (cm A).det := by
  have hd := (A.isUnit_iff_isUnit_det).mp h.isUnit
  have hm : (cm A).det = (A.det : ℂ) := (RingHom.map_det Complex.ofRealHom A).symm
  rw [hm]
  exact hd.map Complex.ofRealHom

#print axioms cm_psd
#print axioms restrict_q
#print axioms cm_det_unit
end Nielsen.Bridge
