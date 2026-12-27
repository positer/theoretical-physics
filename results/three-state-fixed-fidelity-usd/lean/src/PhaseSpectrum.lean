import LoopPaper
import GaugePhysical
import Mathlib.Tactic.LinearCombination
namespace Nielsen.PhaseSpectrum
open Matrix Finset Nielsen.Cyclic Nielsen.CyclicOperational Nielsen.Discriminate
open scoped Matrix ComplexOrder
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

noncomputable def edge (x y c:ℝ) : ℂ :=
 ((x:ℂ) + root*(y:ℂ) + (-1-root)*(c:ℂ))/3
noncomputable def pairRow (x y c:ℝ) : E → ℝ :=
 ![(2*x^2+y*c)/3,(2*y^2+x*c)/3,(2*c^2+x*y)/3,y*c,x*c,x*y]
noncomputable def tplus (x y c:ℝ) := (2*c^3+3*c*x*y+2*x^3+2*y^3)/9
noncomputable def tcyc (x y c:ℝ) := (c^2*y+c*x^2+x*y^2)/3
noncomputable def tripleRow (x y c:ℝ) : E → ℝ :=
 ![tplus x y c,tcyc x y c,tcyc x c y,x*y*c,tcyc x y c,tcyc x c y]

/-- Exact old six Fourier witnesses rewritten in parent coordinates; common trace is 3. -/
theorem rows (x y c:ℝ) (hs:x+y+c=3) (t:Bool) (e:E) :
 value (edge x y c) t e = (if t then tripleRow x y c else pairRow x y c) e := by
  have H : (x:ℂ)+(y:ℂ)+(c:ℂ)=3 := by exact_mod_cast hs
  have C : (c:ℂ)=3-(x:ℂ)-(y:ℂ) := by linear_combination H
  have hc : (starRingEnd ℂ) root = -1-root := root_conj
  apply Complex.ofReal_injective
  rw [show (value (edge x y c) t e:ℂ)=_ from ev_selfconj root _ root_conj t e]
  cases t <;> fin_cases e <;>
    simp [edge,ev,Fw,sig,f,m,tripleRow,pairRow,tplus,tcyc,Matrix.cons_val,hc,C] <;>
    push_cast <;> (try simp only [C]) <;> field_simp <;> grind only [root_poly]

end Nielsen.PhaseSpectrum
