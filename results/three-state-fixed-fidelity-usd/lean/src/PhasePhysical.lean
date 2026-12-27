import PhaseMinimum
namespace Nielsen.PhaseSpectrum
open Matrix Finset Nielsen.Cyclic Nielsen.CyclicOperational Nielsen.Discriminate Nielsen.ChoiDevice
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
/-- Characteristic determinant with spectral parameter s (written det(G-sI)). -/
theorem charDet (x y c:ℝ) (hs:x+y+c=3) (s:ℂ) :
 (Matrix.of (g (edge x y c) (star (edge x y c)))-s • (1:Matrix L L ℂ)).det =
 ((x:ℂ)-s)*((y:ℂ)-s)*((c:ℂ)-s) := by
 have H:(x:ℂ)+(y:ℂ)+(c:ℂ)=3 := by exact_mod_cast hs
 have C:(c:ℂ)=3-(x:ℂ)-(y:ℂ) := by linear_combination H
 have hc : (starRingEnd ℂ) root = -1-root := root_conj
 rw [Matrix.det_fin_three]
 simp [g,next,Matrix.cons_val,Matrix.one_apply,edge,hc,C]
 field_simp;grind only [root_poly]
theorem coordinates (z:ℂ) :
 let x := 1+2*z.re; let y:=1-z.re+Real.sqrt 3*z.im; let c:=1-z.re-Real.sqrt 3*z.im
 x+y+c=3 ∧ edge x y c=z ∧ x*y+y*c+c*x=3*(1-Complex.normSq z) := by
 dsimp only
 have H:=Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
 refine ⟨by ring,?_,?_⟩
 · apply Complex.ext <;> norm_num [edge,root,Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im,Complex.normSq_apply] <;> grind only
 · unfold Complex.normSq; simp;grind only
theorem loopImag (x y c:ℝ) : ((edge x y c)^3).im =
 Real.sqrt 3 * (x-c)*(y-c)*(x-y)/18 := by
 have H:=Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
 norm_num [edge,root,pow_succ,Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
 grind only
theorem loop_nonreal (x y c:ℝ) (xy:x<y) (yc:y<c) : ((edge x y c)^3).im≠0 := by
 rw [loopImag]; apply div_ne_zero
 · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
      (sub_ne_zero.mpr (xy.trans yc).ne)) (sub_ne_zero.mpr yc.ne)) (sub_ne_zero.mpr xy.ne)
 · norm_num
/-- Arbitrary finite positive *ordered* multiplicities, with genuine fixed normalized Choi inputs. -/
theorem deviceOrdered (a b c:ℕ) (ha:0<a) (hab:a≤b) (hbc:b≤c) :
 let D:ℝ:=a+b+c
 let x:=3*a/D;let y:=3*b/D;let v:=3*c/D
 Nielsen.LoopPaper.Tests (choi (@label a b c)) (min (x*y) ((2*x^2+y*v)/3)) (x*y*v) := by
 dsimp only
 have hb0:0<b:=ha.trans_le hab
 have hc0:0<c:=hb0.trans_le hbc
 have P:(0:ℝ)<(a:ℝ)+b+c := by positivity
 have P':(a:ℂ)+b+c≠0 := by exact_mod_cast P.ne'
 have hh:3*(a:ℝ)/((a:ℝ)+b+c)+3*(b:ℝ)/((a:ℝ)+b+c)+3*(c:ℝ)/((a:ℝ)+b+c)=3 := by field_simp <;> ring
 have hg : zval a b c = edge (3*(a:ℝ)/((a:ℝ)+b+c)) (3*(b:ℝ)/((a:ℝ)+b+c)) (3*(c:ℝ)/((a:ℝ)+b+c)) := by
   unfold zval edge; push_cast; field_simp <;> ring
 apply canonicalTests _ _ _ _ hh (by positivity) (by gcongr <;> exact_mod_cast hab) (by gcongr <;> exact_mod_cast hbc)
 · rw [←hg];exact gmat _ _ _ (by omega)
 · rw [parentdet _ _ _ (by omega),isUnit_iff_ne_zero];apply div_ne_zero _ (pow_ne_zero _ P');push_cast;positivity
end Nielsen.PhaseSpectrum
