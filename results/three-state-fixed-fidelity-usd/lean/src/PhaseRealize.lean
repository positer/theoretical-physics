import PhaseGeneral
namespace Nielsen.PhaseSpectrum
open Matrix Finset Nielsen.Cyclic Nielsen.CyclicOperational Nielsen.Discriminate Nielsen.ChoiDevice
open Nielsen.PhaseOrder
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
noncomputable def parent (x y c:ℝ):Matrix L L ℂ:=fun i j=>
 (Real.sqrt ((![(x:ℝ),y,c]:L→ℝ) i/3):ℂ)*f root i j
theorem parentGram {x y c:ℝ} (hx:0≤x) (hy:0≤y) (hc:0≤c) (hs:x+y+c=3):
 (parent x y c)ᴴ*(parent x y c)=Matrix.of (g (edge x y c) (star (edge x y c))) := by
 have s1:((Real.sqrt (x/3):ℂ))^2=(x:ℂ)/3:=by exact_mod_cast (Real.sq_sqrt (by positivity : 0≤x/3))
 have s2:((Real.sqrt (y/3):ℂ))^2=(y:ℂ)/3:=by exact_mod_cast (Real.sq_sqrt (by positivity : 0≤y/3))
 have s3:((Real.sqrt (c/3):ℂ))^2=(c:ℂ)/3:=by exact_mod_cast (Real.sq_sqrt (by positivity : 0≤c/3))
 have sum:(x:ℂ)+(y:ℂ)+(c:ℂ)=3:=by exact_mod_cast hs
 have hstar : (starRingEnd ℂ) root = -1-root := root_conj
 have a1:(Real.sqrt x:ℂ)^2=(x:ℂ):=by exact_mod_cast Real.sq_sqrt hx
 have a2:(Real.sqrt y:ℂ)^2=(y:ℂ):=by exact_mod_cast Real.sq_sqrt hy
 have a3:(Real.sqrt c:ℂ)^2=(c:ℂ):=by exact_mod_cast Real.sq_sqrt hc
 have a4:(Real.sqrt 3:ℂ)^2=3:=by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
 have a5:(Real.sqrt 3:ℂ)≠0:=by exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<3))
 have hroot:=root_poly
 ext i j;fin_cases i <;> fin_cases j <;> simp [-Real.sqrt_div,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ,parent,f,g,next,edge,Matrix.cons_val,hstar] <;> grind only
theorem radius {r:ℝ} (p:Pt r) (hr:0≤r):‖edge p.a p.b p.c‖=r := by
 have e:=p.sum;have f:=p.snd
 have h3:=Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
 apply (sq_eq_sq₀ (norm_nonneg _) hr).mp;rw [Complex.sq_norm]
 simp [edge,root,Complex.normSq_apply,Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im]
 grind only
theorem realize {r:ℝ} (p:Pt r) (h:0<p.a):
 let T:=parent p.a p.b p.c;let z:=edge p.a p.b p.c
 Tᴴ*T=Matrix.of (g z (star z)) ∧ IsUnit (Tᴴ*T).det ∧
 Nielsen.LoopPaper.Tests T p.P₂ p.D := by
 dsimp only
 have hp:=parentGram h.le (h.le.trans p.ab) (h.le.trans (p.ab.trans p.bc)) p.sum
 have d:((Matrix.of (g (edge p.a p.b p.c) (star (edge p.a p.b p.c))):Matrix L L ℂ)).det=
       (p.a:ℂ)*(p.b:ℂ)*(p.c:ℂ) :=by simpa using charDet p.a p.b p.c p.sum 0
 have b:=h.trans_le p.ab;have c:=b.trans_le p.bc
 have un:IsUnit ((parent p.a p.b p.c)ᴴ*(parent p.a p.b p.c)).det := by
   rw [hp,d,isUnit_iff_ne_zero];exact_mod_cast (mul_pos (mul_pos h b) c).ne'
 exact ⟨hp,un,canonicalTests _ _ _ _ p.sum h.le p.ab p.bc hp un⟩
end Nielsen.PhaseSpectrum
