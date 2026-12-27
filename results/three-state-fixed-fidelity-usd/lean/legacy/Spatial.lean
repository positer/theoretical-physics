import LoopPaper
namespace Nielsen.Spatial
open Matrix Finset Nielsen.Cyclic Nielsen.ChoiDevice
open scoped Matrix ComplexOrder
variable {τ α:Type*} [Fintype τ] [DecidableEq τ] [Fintype α]
noncomputable def coeff (T:Matrix α L ℂ) : Matrix (L×L) α ℂ :=
  fun v x => if v.1 = v.2 then T x v.1 / (Real.sqrt 3:ℂ) else 0
noncomputable def reduced (T:Matrix α L ℂ) := coeff T * (coeff T)ᴴ
theorem from_gate (lab:τ→L) (i j:L) (x y:τ) :
  coeff (choi lab) (i,j) (x,y)= (Nielsen.ChoiDevice.control lab) (i,x) (j,y) /
     ((Real.sqrt 3:ℂ)*(Real.sqrt (Fintype.card τ:ℝ):ℂ)) := by
  by_cases hi:i=j <;> by_cases hx:x=y <;> simp [coeff,choi,Nielsen.ChoiDevice.control,gate,
    Matrix.diagonal_apply,hi,hx,Prod.ext_iff,div_div,mul_comm]
theorem entry (T:Matrix α L ℂ) (v w:L×L) :
  (reduced T) v w = if v.1=v.2 ∧ w.1=w.2 then ((Tᴴ*T) w.1 v.1)/3 else 0 := by
  have h3 : ((Real.sqrt 3:ℝ):ℂ)*(Real.sqrt 3:ℝ)=(3:ℂ) := by
    rw [←Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]; norm_num
  by_cases v0:v.1=v.2 <;> by_cases w0:w.1=w.2 <;>
    simp [reduced,Matrix.mul_apply,Matrix.conjTranspose_apply,coeff,v0,w0,div_mul_div_comm,h3,Finset.sum_div]
  apply sum_congr rfl; intro k _; ring
theorem purity (T:Matrix α L ℂ) (z:ℂ) (hg:Tᴴ*T=Matrix.of (g z (star z))) :
    ((reduced T)*(reduced T)).trace=(1+2*(star z*z))/3 := by
  have v (i j:L×L) : (reduced T) i j = if i.1=i.2 ∧ j.1=j.2 then g z (star z) j.1 i.1 / 3 else 0 := by rw [entry,hg]; rfl
  simp only [Matrix.trace,Matrix.mul_apply,Matrix.diag_apply,v,Fintype.sum_prod_type]
  simp [Fin.sum_univ_succ,g,next,Matrix.cons_val]; ring
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
def block (A:Matrix L L ℂ) (d:ℂ) : Matrix (L×L) (L×L) ℂ := fun i j =>
  if i.1=i.2 ∧ j.1=j.2 then A i.1 j.1 else if i=j then d else 0
theorem block_mul (A B:Matrix L L ℂ) (c d:ℂ) :
    block A c * block B d = block (A*B) (c*d) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [Matrix.mul_apply,block,Fintype.sum_prod_type,Fin.sum_univ_succ,Prod.ext_iff]
theorem block_diag (d:L→ℂ) (c:ℂ) :
  block (diagonal d) c= diagonal (fun p:L×L => if p.1=p.2 then d p.1 else c) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases h:i=j <;> by_cases g:k=l <;> by_cases hh:i=k <;> simp_all [block,diagonal_apply,Prod.ext_iff] <;> grind
noncomputable def F : Matrix L L ℂ := Matrix.of (f root)
theorem F_inv : F*Fᴴ=(3:ℂ) • 1 ∧ Fᴴ*F=(3:ℂ) • 1 := by
  have hw:=root_poly; have hc : (starRingEnd ℂ) root = -1-root := root_conj
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [F,f,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ,Matrix.cons_val,hc] <;> grind only
noncomputable def weights (a b c:ℕ) (i:L) : ℂ := ![(a:ℂ),b,c] i / ((a:ℂ)+b+c)
noncomputable def rho3 (a b c:ℕ) : Matrix L L ℂ :=
  fun i j => (g (zval a b c) (star (zval a b c)) j i) / 3
theorem diagonalize (a b c:ℕ) (hd:0<a+b+c) :
  rho3 a b c * F= F*diagonal (weights a b c) := by
  have hw:=root_poly; have hc : (starRingEnd ℂ) root=-1-root := root_conj
  have hh : (a:ℂ)+b+c≠0 := by exact_mod_cast hd.ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_diagonal,Matrix.mul_apply,F,rho3,weights,Fin.sum_univ_succ,
      g,zval,f,next,Matrix.cons_val,hc] <;> (try field_simp [hh]) <;> grind only
theorem block_reduced (a b c : ℕ) (hd:0<a+b+c) :
    reduced (choi (@label a b c))=block (rho3 a b c) 0 := by
  ext i j; rw [entry,gmat _ _ _ hd]; simp [block,rho3]
#print axioms block_mul
#print axioms diagonalize
#print axioms from_gate
#print axioms entry
#print axioms purity
end Nielsen.Spatial
