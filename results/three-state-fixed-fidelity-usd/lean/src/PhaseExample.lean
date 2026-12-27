import PhaseMain
namespace Nielsen.PhaseMain
open Nielsen.PhaseOrder Nielsen.PhaseSpectrum Nielsen.Cyclic Nielsen.ChoiDevice Matrix
open scoped Matrix ComplexOrder
set_option maxHeartbeats 800000
noncomputable def radius48 := Real.sqrt (91/768)
theorem realDeviceInput (a b c:ℕ) (ha:0<a) (hab:a<b) (hbc:b<c) (r:ℝ) (hr:0≤r)
 (p:Pt r) (hx:p.a=3*a/((a:ℝ)+b+c)) (hy:p.b=3*b/((a:ℝ)+b+c)) (hz:p.c=3*c/((a:ℝ)+b+c)) :
 Input (choi (@label a b c)) r := by
 have hdim:0<a+b+c:=by omega
 have hD:0<(a:ℝ)+b+c:=by positivity
 have g:=gmat a b c hdim
 have E:edge p.a p.b p.c=zval a b c:=by rw [hx,hy,hz];unfold edge zval;push_cast;field_simp <;> ring
 have R:=radius p hr;rw [E] at R
 have pa:p.a<p.b:=by rw [hx,hy];apply (div_lt_div_iff_of_pos_right hD).mpr;exact_mod_cast (by omega : 3*a<3*b)
 have pb:p.b<p.c:=by rw [hy,hz];apply (div_lt_div_iff_of_pos_right hD).mpr;exact_mod_cast (by omega : 3*b<3*c)
 have N:=loop_nonreal _ _ _ pa pb;rw [E] at N
 have hn:(a:ℂ)+b+c≠0:=by exact_mod_cast hdim.ne'
 have b0:0<b:=by omega
 have c0:0<c:=by omega
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 · intro i;rw [g];simp [Nielsen.Cyclic.g]
 · rw [g];simpa [Nielsen.Cyclic.g,next,Matrix.cons_val] using R
 · rw [g];simpa [Nielsen.Cyclic.g,next,Matrix.cons_val] using R
 · rw [g];simpa [Nielsen.Cyclic.g,next,Matrix.cons_val] using R
 · rw [parentdet _ _ _ hdim,isUnit_iff_ne_zero];apply div_ne_zero _ (pow_ne_zero _ hn);push_cast;positivity
 · rw [g];simpa [Nielsen.Cyclic.g,next,Matrix.cons_val,pow_succ] using N
/-- Two explicit genuine fixed-Choi devices of target dimension 5+21+22 = 6+17+25 = 48.
Both optimized objective pairs are actual POVM tests; the last two strict comparisons are between devices. -/
theorem example48 :
 5+21+22=48 ∧ 6+17+25=48 ∧ radius48^2=91/768 ∧
 Input (choi (@label 5 21 22)) radius48 ∧ Input (choi (@label 6 17 25)) radius48 ∧
 Nielsen.LoopPaper.Tests (choi (@label 5 21 22)) (105/256) (1155/2048) ∧
 Nielsen.LoopPaper.Tests (choi (@label 6 17 25)) (51/128) (1275/2048) ∧
 (51:ℝ)/128<105/256 ∧ (1155:ℝ)/2048<1275/2048 := by
 have sq:radius48^2=91/768:=Real.sq_sqrt (by norm_num)
 let p:Pt radius48:=⟨5/16,21/16,22/16,by norm_num,by norm_num,by norm_num,by rw [sq];norm_num⟩
 let v:Pt radius48:=⟨6/16,17/16,25/16,by norm_num,by norm_num,by norm_num,by rw [sq];norm_num⟩
 have hr:0≤radius48:=Real.sqrt_nonneg _
 have a:=realDeviceInput 5 21 22 (by decide) (by decide) (by decide) _ hr p (by norm_num[p]) (by norm_num[p]) (by norm_num[p])
 have b:=realDeviceInput 6 17 25 (by decide) (by decide) (by decide) _ hr v (by norm_num[v]) (by norm_num[v]) (by norm_num[v])
 have s:=deviceOrdered 5 21 22 (by decide) (by decide) (by decide)
 have t:=deviceOrdered 6 17 25 (by decide) (by decide) (by decide)
 norm_num [min_def] at s t
 exact ⟨by decide,by decide,sq,a,b,s,t,by norm_num,by norm_num⟩
end Nielsen.PhaseMain
