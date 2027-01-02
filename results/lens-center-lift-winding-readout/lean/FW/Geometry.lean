import FW.TwoBudget
set_option autoImplicit false
noncomputable section
open Complex
namespace FW
theorem negative_doublet (w:ℕ) : ζ^(-(3*(w:ℤ)))=ζ^(12*w) := by
  rw [zpow_neg]; change (ζ^(3*w))⁻¹=ζ^(12*w)
  apply inv_eq_of_mul_eq_one_right; rw [←pow_add,primitive.pow_eq_one_iff_dvd]; exact ⟨w,by omega⟩
theorem matrix_central : U 8 = z • U 5 := by
  rw [U,U,←Matrix.diagonal_smul]; apply congrArg Matrix.diagonal; funext i; exact central_lift i
def fixed (w:ℕ) : Submodule ℂ (Fin 5→ℂ) := (U w).mulVecLin.eqLocus LinearMap.id
theorem mem_fixed (w:ℕ) (v:Fin 5→ℂ): v∈fixed w ↔ ∀ i,¬fixIndex w i→v i=0 := fixed_vectors _ _
def coordinates (w:ℕ) : fixed w ≃ₗ[ℂ] ({i:Fin 5 // fixIndex w i}→ℂ) where
  toFun v :=fun i=>v.val i.val
  invFun f:=⟨fun i=>if h:fixIndex w i then f ⟨i,h⟩ else 0, (mem_fixed w _).mpr (by intro i hh; simp [hh])⟩
  left_inv := by intro v; ext i; by_cases h:fixIndex w i
                 · simp [h]
                 · simpa [h] using ((mem_fixed w v.val).mp v.property i h).symm
  right_inv := by intro f; funext i; simp [i.property]
  map_add' := by intro; intros; rfl
  map_smul' := by intro; intros; rfl
theorem rank_fixed (w:Fin 15) (hw:admissible w) :
    Module.finrank ℂ (fixed w.val)=if w.val=5 ∨ w.val=10 then 2 else 0 := by
  rw [(coordinates w.val).finrank_eq,Module.finrank_pi,Fintype.card_subtype, fixed_counts _ hw]
end FW
