import FW.Base
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
set_option autoImplicit false
noncomputable section
open Complex
namespace FW
theorem primitive : IsPrimitiveRoot ζ 15 := by simpa [ζ] using Complex.isPrimitiveRoot_exp 15 (by decide)
theorem root_mod (a b:ℕ) : ζ^a=ζ^b ↔ a%15=b%15 := by
  rw [primitive.isOfFinOrder (by decide) |>.pow_inj_mod,←primitive.eq_orderOf]
theorem conj_eq_inv (x:ℂ) (h:‖x‖=1) : x*star x=1 := by
  change x*(starRingEnd ℂ) x=1; rw [Complex.mul_conj',h]; norm_num
theorem unitary (w:ℕ) :
    U w * (U w).conjTranspose=1 ∧ (U w).conjTranspose * U w=1 := by
  rw [U,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  constructor <;> rw [← Matrix.diagonal_one] <;> congr 1 <;> funext i
  · exact conj_eq_inv _ (eigen_unit w i)
  · rw [mul_comm]; exact conj_eq_inv _ (eigen_unit w i)
theorem det_one (w:ℕ) : (U w).det=1 := by
  rw [U,Matrix.det_diagonal]; simp [Fin.prod_univ_succ,eig]
  rw [←pow_add,←pow_add,←pow_add,←pow_add]
  apply (primitive.pow_eq_one_iff_dvd _).mpr
  exact ⟨2*w,by omega⟩
theorem pow_one_iff (w k:ℕ) : U w ^ k=1 ↔ 15∣w*k := by
  rw [winding_matrix,←Matrix.diagonal_one,Matrix.diagonal_injective.eq_iff]
  constructor
  · intro h
    have h0 := congrFun h (0:Fin 5)
    change (ζ^(2*w))^k=1 at h0
    rw [←pow_mul,primitive.pow_eq_one_iff_dvd,mul_assoc] at h0
    exact (by decide : Nat.Coprime 15 2).dvd_of_dvd_mul_left h0
  · intro h; funext i
    change (ζ ^ ((if i.val<3 then 2 else 12)*w))^k=1
    rw [←pow_mul,primitive.pow_eq_one_iff_dvd,mul_assoc]
    exact dvd_mul_of_dvd_right h _
theorem exact_order (w:Fin 15) : orderOf (U w.val)=15/Nat.gcd 15 w.val := by
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one,pow_one_iff]; fin_cases w <;> decide
  · have h := (pow_one_iff w.val (orderOf (U w.val))).mp (pow_orderOf_eq_one _)
    generalize orderOf (U (w:ℕ))=k at h ⊢
    have aux : ∀ (w v:Fin 15), (w.val*v.val)%15=0 → (15/Nat.gcd 15 w.val) ∣ v.val := by decide
    have hr : (w.val*(k%15))%15=0 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; exact Nat.dvd_iff_mod_eq_zero.mp h
    have h1 := aux w ⟨k%15,Nat.mod_lt _ (by decide)⟩ hr
    have h2 : 15/Nat.gcd 15 w.val ∣ 15 := by fin_cases w <;> decide
    rw [← Nat.mod_add_div k 15]; exact dvd_add h1 (dvd_mul_of_dvd_left h2 _)
def fixIndex (w:ℕ) (i:Fin 5) : Prop := (((if i.val<3 then 2 else 12)*w)%15)=0
instance (w:ℕ) (i:Fin 5) : Decidable (fixIndex w i) := inferInstanceAs (Decidable (_=0))
theorem eig_fixed (w:ℕ) (i:Fin 5) : eig w i=1 ↔ fixIndex w i := by rw [eig, primitive.pow_eq_one_iff_dvd,Nat.dvd_iff_mod_eq_zero]; rfl
theorem fixed_vectors (w:ℕ) (v:Fin 5→ℂ) :
   (U w).mulVec v=v ↔ ∀ i, ¬fixIndex w i → v i=0 := by
  constructor
  · intro h i hn
    have hi := congrFun h i; rw [U,Matrix.mulVec_diagonal] at hi
    have hp : (eig w i - 1)*v i=0 := by linear_combination hi
    exact (mul_eq_zero.mp hp).resolve_left (fun he=>hn ((eig_fixed w i).mp (sub_eq_zero.mp he)))
  · intro h; funext i; rw [U,Matrix.mulVec_diagonal]
    by_cases hh:fixIndex w i
    · rw [(eig_fixed _ _).mpr hh,one_mul]
    · rw [h i hh,mul_zero]
theorem fixed_counts (w:Fin 15) (ha:admissible w) :
    (Finset.univ.filter (fixIndex w.val)).card=if w.val=5 ∨ w.val=10 then 2 else 0 := by
  revert ha; fin_cases w <;> decide
def action (w:ℕ) (X: Matrix (Fin 5) (Fin 5) ℂ) := U w * X * (U w).conjTranspose
theorem action_entry (w:ℕ) (X: Matrix (Fin 5) (Fin 5) ℂ) (i j:Fin 5) :
  action w X i j=eig w i*X i j*star (eig w j) := by
  simp only [action,U,Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul]; rfl
theorem actual_blind (X: Matrix (Fin 5) (Fin 5) ℂ) : action 8 X=action 5 X := by
  ext i j; rw [action_entry,action_entry,central_lift,central_lift,star_mul]
  calc _ = (z*star z)*(eig 5 i*X i j*star (eig 5 j)) := by ring
       _ = _ := by rw [conj_eq_inv _ z_unit,one_mul]
end FW
