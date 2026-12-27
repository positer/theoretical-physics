import Flat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
namespace Nielsen.Cyclic
open Matrix Finset
open scoped Matrix ComplexOrder
abbrev L := Fin 3
abbrev E := Fin 6
def m : E→L := ![0,1,2,0,1,2]
def first : E→L := ![1,2,0,2,0,1]
def second : E→L := ![2,0,1,1,2,0]
def next : L→L := ![1,2,0]
def g (z b:ℂ) (i j:L) := if i=j then 1 else if j=next i then z else b
def sig : E→ℂ := ![1,1,1,-1,-1,-1]
def f (w:ℂ) : L→L→ℂ :=
 ![![1,1,1],![1,w,-1-w],![1,-1-w,w]]
def v (w:ℂ) (i a:E) := (if (i.val<3) then 1 else sig a) * f w (m a) (m i)
def B (z b:ℂ) (three:Bool) (i j:E) :=
  g z b (first i) (first j) * g z b (second i) (second j) *
    (if three then g z b (m i) (m j) else 1)
def Fw (z b:ℂ) (three:Bool) (a:E) := (z^2+sig a*b)*(if three then z else 1)
def ev (w z b:ℂ) (three:Bool) (a:E) := 1+sig a*z*b +
  Fw z b three a * f w (m a) 1 + Fw b z three a * f w (m a) 2

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
def modes (w:ℂ) : Matrix E E ℂ := Matrix.of (v w)
theorem column (w z b:ℂ) (hw:w^2+w+1=0) (three:Bool) (a i:E) :
  ∑ j, B z b three i j * v w j a = v w i a * ev w z b three a := by
  cases three <;> fin_cases a <;> fin_cases i <;>
    simp [Fin.sum_univ_succ,B,v,Fw,ev,g,first,second,m,next,sig,f,Matrix.cons_val] <;> grind only

theorem conjugate_unit (w:ℂ) (hw:w^2+w+1=0) (hb:star w = -1-w) (i a:E) :
  star (v w i a) * v w i a = 1 := by
  fin_cases i <;> fin_cases a <;>
    simp [v,sig,f,m,Matrix.cons_val,star_neg,star_sub,hb] <;> grind only

theorem frame (w:ℂ) (hw:w^2+w+1=0) (hb:star w = -1-w) :
    modes w * (modes w)ᴴ = (6:ℂ) • 1 := by
  have hc : (starRingEnd ℂ) w = -1-w := hb
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, v, Matrix.conjTranspose_apply,
      m,sig,f,modes,Matrix.cons_val,star_neg,star_sub,hc, Matrix.one_apply] <;> grind only

theorem ev_selfconj (w z:ℂ) (hb:star w= -1-w) (t:Bool) (a:E) :
    ((ev w z (star z) t a).re : ℂ) = ev w z (star z) t a := by
  apply Complex.conj_eq_iff_re.mp
  have hc : (starRingEnd ℂ) w = -1-w := hb
  cases t <;> fin_cases a <;> simp [ev,Fw,sig,f,m,Matrix.cons_val,hc] <;> ring
noncomputable def root : ℂ := ⟨-1/2,Real.sqrt 3/2⟩
theorem root_poly : root^2+root+1=0 := by
  apply Complex.ext <;>
    norm_num [root,Complex.mul_re,Complex.mul_im,pow_two] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
theorem root_conj : star root = -1-root := by
  apply Complex.ext <;> norm_num [root] <;> ring
#print axioms ev_selfconj
#print axioms root_poly
#print axioms root_conj
#print axioms column
#print axioms conjugate_unit
#print axioms frame
end Nielsen.Cyclic
