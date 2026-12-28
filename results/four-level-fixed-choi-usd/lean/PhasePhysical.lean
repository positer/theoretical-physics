import PhaseMinimum
namespace Nielsen.PhaseSpectrum
open Matrix Finset Nielsen.Cyclic Nielsen.CyclicOperational Nielsen.Discriminate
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
end Nielsen.PhaseSpectrum
