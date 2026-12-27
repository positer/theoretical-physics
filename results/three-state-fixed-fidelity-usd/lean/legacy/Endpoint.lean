import Spatial
namespace Nielsen.Endpoint
open Matrix Finset Nielsen.Cyclic Nielsen.ChoiDevice Nielsen.Spatial
open scoped Matrix ComplexOrder
noncomputable def V := block F 1
theorem block_one : block (1:Matrix L L ℂ) 1=1 := by
  rw [←Matrix.diagonal_one,block_diag]; simp
theorem V_unit : IsUnit V.det := by
  have h : V * block ((3:ℂ)⁻¹ • Fᴴ) 1=1 := by
    unfold V
    rw [block_mul,Matrix.mul_smul,F_inv.1,smul_smul]
    norm_num [block_one]
  have e := congrArg Matrix.det h
  simp only [Matrix.det_mul, Matrix.det_one] at e
  apply isUnit_iff_ne_zero.mpr
  intro hz; rw [hz, zero_mul] at e; exact zero_ne_one e
noncomputable def lambdas (a b c:ℕ) (i:L×L) : ℂ := if i.1=i.2 then weights a b c i.1 else 0
theorem spectr (a b c:ℕ) (hd:0<a+b+c) :
  let T:=choi (@label a b c)
  let eig:=lambdas a b c
  (reduced T).charpoly = ∏ i, (Polynomial.X-Polynomial.C (eig i)) ∧
  (coeff T).rank=Fintype.card {i // eig i≠0} := by
  dsimp only
  have he : reduced (choi (@label a b c))*V=V*diagonal (lambdas a b c) := by
    rw [block_reduced _ _ _ hd]
    change block _ _ * block _ _ = block _ _ * diagonal (fun i:L×L => if i.1=i.2 then weights a b c i.1 else 0)
    rw [← block_diag,block_mul,block_mul,diagonalize _ _ _ hd]
    simp
  constructor
  · rw [← Matrix.charpoly_diagonal]
    exact Matrix.charpoly_eq_of_mul_eq_mul (isUnit_iff_ne_zero.mp V_unit) he
  · calc
      _ = (reduced (choi (@label a b c))).rank := (Matrix.rank_self_mul_conjTranspose _).symm
      _ = (reduced (choi (@label a b c)) * V).rank := (Matrix.rank_mul_eq_left_of_isUnit_det _ _ V_unit).symm
      _ = (V*diagonal (lambdas a b c)).rank := congrArg Matrix.rank he
      _ = _ := by rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ V_unit, Matrix.rank_diagonal]
open scoped ComplexOrder
noncomputable def term (x:ℝ) := -x*Real.log x/Real.log 2
/-- Evaluate −Σ λ log₂ λ over the eigenvalues with algebraic multiplicity. For our positive
trace-one matrix the polynomial roots are precisely the nonnegative density eigenvalues. -/
noncomputable def bits (R:Matrix (L×L) (L×L) ℂ) :=
  (R.charpoly.roots.map (fun z:ℂ => term z.re)).sum
theorem density (a b c:ℕ) (hd:0<a+b+c) :
  (reduced (choi (@label a b c))).PosSemidef ∧ (reduced (choi (@label a b c))).trace=1 := by
  refine ⟨Matrix.posSemidef_self_mul_conjTranspose _,?_⟩
  rw [block_reduced _ _ _ hd]
  norm_num [Matrix.trace,Matrix.diag_apply,block,rho3,g,next,Fintype.sum_prod_type,Fin.sum_univ_succ]
theorem bits_weights (a b c:ℕ) (hd:0<a+b+c) :
  bits (reduced (choi (@label a b c))) = ∑ i, term ((lambdas a b c i).re) := by
  have hp := (spectr a b c hd).1
  unfold bits
  rw [hp,Polynomial.roots_prod]
  · simp [Function.comp_def]
  · simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]
theorem endpoint_rank :
    (coeff (choi (@label 4 1 1))).rank=3 ∧ (coeff (choi (@label 3 3 0))).rank=2 := by
  rw [(spectr 4 1 1 (by decide)).2,(spectr 3 3 0 (by decide)).2]
  constructor <;> rw [Fintype.card_subtype,Finset.card_filter] <;>
    norm_num [Fintype.sum_prod_type,Fin.sum_univ_succ,lambdas,weights,Matrix.cons_val]
  · rw [show ({x:L×L | x.1=x.2 ∧ ¬(![(4:ℂ),1,1] x.1)=0} : Finset (L×L)) = {(0,0),(1,1),(2,2)} by
      ext ⟨i,j⟩; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val]]
    decide
  · rw [show ({x:L×L | x.1=x.2 ∧ ¬(![(3:ℂ),3,0] x.1)=0} : Finset (L×L)) = {(0,0),(1,1)} by
      ext ⟨i,j⟩; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val]]
    decide
theorem endpoint_entropy :
    bits (reduced (choi (@label 4 1 1)))=Real.log 3/Real.log 2-1/3 ∧
    bits (reduced (choi (@label 3 3 0)))=1 := by
  rw [bits_weights 4 1 1 (by decide),bits_weights 3 3 0 (by decide)]
  have h2 : Real.log 2≠0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have ln6 : Real.log 6=Real.log 2+Real.log 3 := by
    rw [←Real.log_mul (by norm_num : (2:ℝ)≠0) (by norm_num : (3:ℝ)≠0)]; norm_num
  norm_num [Fintype.sum_prod_type,Fin.sum_univ_succ,lambdas,weights,Matrix.cons_val,term,Complex.div_re,
    Complex.normSq_apply,Real.log_div, ln6]
  field_simp; ring
theorem parent_spectrum (a b c:ℕ) (hd:0<a+b+c) :
    (((choi (@label a b c))ᴴ * (choi (@label a b c))).charpoly) =
       ∏ i, (Polynomial.X - Polynomial.C (3*weights a b c i)) := by
  have hF : IsUnit F.det := by
    have eq := congrArg Matrix.det F_inv.1
    rw [Matrix.det_mul,Matrix.det_smul] at eq
    apply isUnit_iff_ne_zero.mpr
    intro h; rw [h,zero_mul] at eq
    norm_num [L] at eq
  have hG : ((choi (@label a b c))ᴴ * choi (@label a b c))ᵀ = (3:ℂ) • rho3 a b c := by
    rw [gmat _ _ _ hd]; ext i j
    simp [rho3,Matrix.transpose_apply]; ring
  rw [←Matrix.charpoly_transpose,hG,←Matrix.charpoly_diagonal]
  apply Matrix.charpoly_eq_of_mul_eq_mul (isUnit_iff_ne_zero.mp hF)
  rw [Matrix.smul_mul,diagonalize _ _ _ hd,←Matrix.mul_smul]
  congr 1; ext i j; by_cases h:i=j <;> simp [Matrix.diagonal_apply,h]
theorem common_dimension (p q:ℕ) (h:2*p≤q) :
  Fintype.card (Dim (q+2*p) (q-p) (q-p))=3*q ∧ Fintype.card (Dim (q+p) (q+p) (q-2*p))=3*q := by
  simp [Dim]; omega
#print axioms common_dimension
#print axioms parent_spectrum
#print axioms density
#print axioms bits_weights
#print axioms endpoint_rank
#print axioms endpoint_entropy
#print axioms spectr
end Nielsen.Endpoint
