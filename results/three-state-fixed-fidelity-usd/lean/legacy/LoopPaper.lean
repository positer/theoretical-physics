import ChoiDevice
namespace Nielsen.LoopPaper
open Matrix Finset Nielsen.Cyclic Nielsen.CyclicOperational Nielsen.ChoiDevice Nielsen.Discriminate Nielsen.Reversal
open scoped Matrix ComplexOrder
set_option synthInstance.maxSize 4096
set_option maxRecDepth 10000
variable {α : Type*} [Fintype α] [DecidableEq α]
def Tests (T : Matrix α L ℂ) (p₂ p₃:ℝ) : Prop :=
 (Achieves (pairs T) (fun _ => p₂) ∧ ∀ p,Achieves (pairs T) p → (∑ i,p i)/6≤p₂) ∧
 (Achieves (triples T) (fun _ => p₃) ∧ ∀ p,Achieves (triples T) p → (∑ i,p i)/6≤p₃)
/-- Same target dimension 3q on both arms, explicit realizations of both actual tests
and strict reversal; no projective phases or numerical optimizations are assumptions. -/
theorem family (p q:ℕ) (hp:0<p) (hq:3*p<q) :
  let r:ℝ:=(p:ℝ)/q
  let a:=choi (@label (q+2*p) (q-p) (q-p))
  let b:=choi (@label (q+p) (q+p) (q-2*p))
  Tests a (opt false false r) (opt false true r) ∧
  Tests b (opt true false r) (opt true true r) ∧
  opt false false r < opt true false r ∧ opt true true r < opt false true r := by
  dsimp only
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  have hq' : (0:ℝ)<q := by exact_mod_cast (by omega : 0<q)
  have rr : (p:ℝ)/q<1/3 := by
    apply (div_lt_iff₀ hq').mpr
    have hh:3*(p:ℝ)<q := by exact_mod_cast hq
    linarith
  have hr := div_pos hp' hq'
  have hh : (p:ℝ)/q≤1/2 := by linarith
  obtain ⟨za,zb⟩:=rational_devices p q hp (by omega)
  have a:=all_devices (q+2*p) (q-p) (q-p) (by omega) (by omega) (by omega)
  have b:=all_devices (q+p) (q+p) (q-2*p) (by omega) (by omega) (by omega)
  simp only [za,zb,optimum _ _ _ hr.le hh] at a b
  have h:=reversal ((p:ℝ)/q) hr rr
  simp only [optimum _ _ _ hr.le hh] at h
  exact ⟨a,b,h⟩
noncomputable def vals3 (t:Bool) : E→ℝ := if t then ![5/4,23/24,25/24,3/4,23/24,25/24] else
  ![5/3,11/12,2/3,1/2,3/4,3/2]
theorem genuine_vals (t:Bool) (e:E) : value (zval 3 2 1) t e=vals3 t e := by
  have hw := root_poly
  have hc : (starRingEnd ℂ) root = -1-root := root_conj
  apply Complex.ofReal_injective
  rw [show (value (zval 3 2 1) t e:ℂ)=_ from ev_selfconj root _ root_conj t e]
  cases t <;> fin_cases e <;>
    norm_num [zval,ev,Fw,f,sig,m,vals3,Matrix.cons_val,hc] <;> grind only
theorem genuine_min (t:Bool) : minimum (zval 3 2 1) t = if t then 3/4 else 1/2 := by
  obtain ⟨a,ha,hb⟩:=minimum_attained (zval 3 2 1) t
  apply le_antisymm
  · have hh:=hb 3; rw [genuine_vals] at hh; cases t <;> norm_num [vals3,Matrix.cons_val] at hh ⊢ <;> exact hh
  · rw [←ha,genuine_vals]; cases t <;> fin_cases a <;> norm_num [vals3,Matrix.cons_val]
theorem genuine_nonreal : ((zval 3 2 1)^3).im ≠ 0 := by
  norm_num [zval,root,Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_succ]
  have h := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  nlinarith [mul_pos h (by norm_num : (0:ℝ)<1), congrArg (fun x:ℝ=>x*Real.sqrt 3) h2]
theorem genuine_device : Tests (choi (@label 3 2 1)) (1/2) (3/4) := by
  have h:=all_devices 3 2 1 (by decide) (by decide) (by decide)
  simpa only [Tests,genuine_min,ite_false,ite_true,Bool.false_eq_true] using h
theorem calibration (r:ℝ) :
  star (branch false r)*branch false r=(r:ℂ)^2 ∧ star (branch true r)*branch true r=(r:ℂ)^2 ∧
  (branch false r)^3=(r:ℂ)^3 ∧ (branch true r)^3= -(r:ℂ)^3 := by
  have hw:=root_poly
  have hc : (starRingEnd ℂ) root = -1-root := root_conj
  simp [branch,hc]; repeat' constructor <;> grind only
#print axioms calibration
#print axioms family
#print axioms genuine_vals
#print axioms genuine_min
#print axioms genuine_nonreal
#print axioms genuine_device
end Nielsen.LoopPaper
