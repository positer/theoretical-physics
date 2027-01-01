import NTag.Qutrit
namespace NTag.Qutrit
noncomputable section
open scoped BigOperators
def oneIn : Matrix I3 (Fin 1) ℂ := fun _ _ => ((Real.sqrt 3 / 3 : ℝ) : ℂ)
def realTwo : Matrix I3 (Fin 2) ℝ := let z := Real.sqrt 3 / 6; ![![1/2,z],![-1/2,z],![0,-2*z]]
def twoIn : Matrix I3 (Fin 2) ℂ := fun i j => (realTwo i j:ℂ)
def threeIn : Matrix I3 I3 ℂ := fun i j => ((if i=j then Real.sqrt 3 / 3 else 0:ℝ):ℂ)
def modelDensity (a b : ℝ) : Matrix I3 I3 ℂ := fun i j => if i=j then (a:ℂ) else (b:ℂ)
private theorem densityValues (a b : ℝ) :
    tr0 (modelDensity a b) = 3*(a:ℂ) ∧ pos (modelDensity a b)=0 ∧
    off (modelDensity a b)=6*b^2 := by
  norm_num [tr0,pos,off,modelDensity,Sq,diagPhase,omega, Fin.sum_univ_three,
     Complex.star_def, Complex.normSq_apply,Complex.ext_iff,Complex.mul_re,Complex.mul_im]
  <;> constructor <;> ring
theorem density_score (b : ℝ) : score (modelDensity (1/3) b)=1-2*b^2 := by
  obtain ⟨h,j,k⟩ := densityValues (1/3) b
  rw [score,h,j,k]
  norm_num [Sq, Complex.normSq_apply]
  <;> ring
theorem one_density : xmat oneIn oneIn = modelDensity (1/3) (1/3) := by
  have h := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  ext i j : 1
  rw [xmat_entry]
  simp only [oneIn,Fin.sum_univ_one,modelDensity,ite_self,Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_mul,Complex.ofReal_inj]
  nlinarith
theorem two_density : xmat twoIn twoIn = modelDensity (1/3) (-1/6) := by
  have h := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  ext i j : 1
  rw [xmat_entry]
  simp only [twoIn, Fin.sum_univ_two,Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_mul,←Complex.ofReal_add]
  have hr : modelDensity (1/3) (-1/6) i j = ((if i=j then 1/3 else -1/6 : ℝ):ℂ) := by by_cases h:i=j <;> simp [modelDensity,h]
  rw [hr, Complex.ofReal_inj]
  fin_cases i <;> fin_cases j <;> norm_num [realTwo] <;> nlinarith
theorem three_density : xmat threeIn threeIn = modelDensity (1/3) 0 := by
  have h := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  ext i j : 1
  rw [xmat_entry]
  simp only [threeIn,Fin.sum_univ_three,Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_mul,←Complex.ofReal_add]
  fin_cases i <;> fin_cases j <;>
    norm_num [modelDensity,←Complex.ofReal_div,←Complex.ofReal_one,Complex.ofReal_inj] <;>
    first | exact_mod_cast (by nlinarith [h] : (_:ℝ) = _) | nlinarith
theorem achieved : score (xmat oneIn oneIn)=7/9 ∧ score (xmat twoIn twoIn)=17/18 ∧
    score (xmat threeIn threeIn)=1 := by rw [one_density,two_density,three_density]; norm_num [density_score]
end
end NTag.Qutrit
