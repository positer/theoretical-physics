import Decode
open Matrix
open scoped Matrix.Norms.L2Operator
namespace TorusExact
noncomputable section
def PauliX : Mat := mkM 0 1 0
def PauliZ : Mat := mkM 1 0 (-1)
theorem pauliX_norm : ‖PauliX‖=1 := by
  apply CStarRing.norm_of_mem_unitary
  rw [Unitary.mem_iff]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [PauliX,mkM,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply]
theorem pauliZ_norm : ‖PauliZ‖=1 := by
  apply CStarRing.norm_of_mem_unitary
  rw [Unitary.mem_iff]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [PauliZ,mkM,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply]
theorem dec_pauli (D : ℝ) (v : Fin 4 → ℝ) :
   dec D v = (1/(4*D)) • (((v 2+v 3) • (1:Mat)+(v 2-v 3) • PauliX)
                          +(2*(v 0-v 1)) • PauliZ) := by
  apply congrArg (fun M : Mat => (1/(4*D)) • M)
  ext i j; fin_cases i <;> fin_cases j <;> simp [PauliX,PauliZ,mkM]
  ring
theorem abs_pair (p m : ℝ) (t : ℝ) (hp : |p|≤t) (hm : |m|≤t) :
    |p+m|+|p-m| ≤ 2*t := by
  obtain ⟨hp1,hp2⟩ := abs_le.mp hp
  obtain ⟨hm1,hm2⟩ := abs_le.mp hm
  rcases le_total 0 (p+m) with h|h <;> rcases le_total 0 (p-m) with k|k <;>
    simp [abs_of_nonneg,abs_of_nonpos,h,k] <;> linarith
theorem dec_op_bound (D : ℝ) (hd : 0<D) (v : Fin 4 → ℝ) (t : ℝ)
    (hv : ∀ i, |v i| ≤ t) : ‖dec D v‖ ≤ 3/(2*D)*t := by
  let A := (v 2+v 3) • (1:Mat)
  let B := (v 2-v 3) • PauliX
  let C := (2*(v 0-v 1)) • PauliZ
  have hab := abs_pair _ _ t (hv 2) (hv 3)
  have hc : |v 0-v 1| ≤ 2*t := by
    have h := abs_sub_le (v 0) 0 (v 1)
    simp only [sub_zero,zero_sub,abs_neg] at h
    linarith [hv 0,hv 1]
  have hsum : ‖(A+B)+C‖ ≤ 6*t := by
    calc
      _ ≤ (‖A‖+‖B‖)+‖C‖ := le_trans (norm_add_le _ _) (add_le_add_left (norm_add_le _ _) _)
      _ ≤ 6*t := by
        simp only [A,B,C,norm_smul,Real.norm_eq_abs,norm_one,pauliX_norm,pauliZ_norm,mul_one,abs_mul]
        norm_num; linarith
  rw [dec_pauli,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  calc _ ≤ (1/(4*D))*(6*t) := mul_le_mul_of_nonneg_left hsum (by positivity)
       _ = _ := by ring
theorem dec_op_sharp (D : ℝ) (hd : 0<D) :
    ∃ v : Fin 4 → ℝ, (∀ i, |v i| ≤ 1) ∧ ‖dec D v‖ = 3/(2*D) := by
  let v : Fin 4 → ℝ := ![1,-1,1,1]
  have h : ∀ i, |v i| ≤ 1 := by intro i; fin_cases i <;> norm_num [v]
  refine ⟨v,h,le_antisymm (by simpa using dec_op_bound D hd v 1 h) ?_⟩
  have e : dec D v = Matrix.diagonal (![6/(4*D),(-2)/(4*D)] : Fin 2 → ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dec,v,mkM] <;> ring
  rw [e,Matrix.l2_opNorm_diagonal]
  have h0 := norm_le_pi_norm (![6/(4*D),(-2)/(4*D)] : Fin 2 → ℝ) 0
  simp only [Matrix.cons_val_zero,Real.norm_eq_abs,abs_of_pos (show 0<6/(4*D) by positivity)] at h0
  calc _ = 6/(4*D) := by ring
       _ ≤ _ := h0
end
#print axioms pauliX_norm
#print axioms pauliZ_norm
#print axioms dec_pauli
#print axioms abs_pair
#print axioms dec_op_bound
#print axioms dec_op_sharp
end TorusExact
