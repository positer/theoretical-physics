import CutModel
open Matrix
open scoped Matrix.Norms.L2Operator
namespace TorusExact
open TorusBridge
noncomputable section
def scaled (N : ℕ) (G : Mat) (y : X) (i : Fin 4) : ℝ :=
  -(3*reads N G y i)/((wt N)^2*coeff N i)
theorem coeff_pos (N : ℕ) (hn : 1≤N) (i : Fin 4) : 0 < (wt N)^2*coeff N i := by
  have h : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  fin_cases i <;> simp [coeff,wt] <;> positivity
theorem scaled_model (N : ℕ) (hn : 1≤N) (a b c : ℝ) (h : (mkM a b c).PosSemidef) (y : X) :
    scaled N (mkM a b c) y = vals (D0 N) (B0 N) a b c := by
  funext i
  apply (div_eq_iff (coeff_pos N hn i).ne').mpr
  rw [reads_polynomial N hn a b c h y i]; ring
def dec (D : ℝ) (v : Fin 4 → ℝ) : Mat :=
  (1/(4*D)) • mkM (v 2+v 3+2*(v 0-v 1)) (v 2-v 3) (v 2+v 3-2*(v 0-v 1))
theorem dec_model (D B a b c : ℝ) (hd : D≠0) :
    dec D (vals D B a b c) = mkM a b c * mkM a b c := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dec,vals,mkM,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp <;> ring
theorem dec_measured (N : ℕ) (hn : 1≤N) (G : Mat) (hG : G.PosSemidef) (y : X) :
    dec (D0 N) (scaled N G y) = G*G := by
  have sh : G 1 0 = G 0 1 := by simpa using hG.isHermitian.apply (0:Fin 2) 1
  have rep : mkM (G 0 0) (G 0 1) (G 1 1) = G := by
    ext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact sh.symm
  generalize ha : G 0 0 = a at rep
  generalize hb : G 0 1 = b at rep
  generalize hc : G 1 1 = c at rep
  subst G
  rw [scaled_model N hn a b c hG y, dec_model _ _ _ _ _ (parameter_range N hn).1.ne']
theorem dec_add (D : ℝ) (x y : Fin 4 → ℝ) : dec D (x+y)= dec D x + dec D y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dec,mkM] <;> ring
theorem dec_sub (D : ℝ) (x y : Fin 4 → ℝ) : dec D (x-y)= dec D x - dec D y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dec,mkM] <;> ring
end
#print axioms coeff_pos
#print axioms scaled_model
#print axioms dec_model
#print axioms dec_measured
#print axioms dec_add
#print axioms dec_sub
end TorusExact
