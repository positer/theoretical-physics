import PairFourier5
import PairScalar5
noncomputable section
open scoped BigOperators
namespace S5
def beta (z:ℂ) (x l:ℝ):ℝ := (vn z x l).re / ‖vn z x l‖
def perp (z:ℂ) (x l:ℝ):ℝ := (vn z x l).im / ‖vn z x l‖
theorem vnre (z:ℂ) (x l:ℝ) : (vn z x l).re=x-l*(1-z.re) := by simp [vn]; ring
theorem vnim (z:ℂ) (x l:ℝ): (vn z x l).im=l*z.im := by simp [vn]
theorem Lne (k:I):L k≠0 := by
 unfold L; split_ifs
 · norm_num
 · exact p_pos.ne'
 · exact neg_ne_zero.mpr h_pos.ne'
theorem vnpos (z:ℂ) (hs:z.im≠0) (x l:ℝ) (hl:l≠0):0<‖vn z x l‖ := by
 apply norm_pos_iff.mpr; intro hz
 have H:=congrArg Complex.im hz
 simp [vnim,hl,hs] at H
theorem scaleNorm (z:ℂ) (x l v t:ℝ) (ht:0<t) (hr:x-l*(1-z.re)=t*v)
 (hi:l^2=t^2) : ‖vn z x l‖= t*Real.sqrt (v^2+z.im^2) := by
 have hs:=Complex.sq_norm (vn z x l)
 simp only [Complex.normSq_apply,vnre,vnim,hr] at hs
 have hQ := Real.sq_sqrt (show 0≤v^2+z.im^2 by positivity)
 have hh : ‖vn z x l‖^2=(t*Real.sqrt (v^2+z.im^2))^2 := by
  rw [hs,mul_pow,hQ]; linear_combination z.im^2*hi
 nlinarith only [hh,norm_nonneg (vn z x l),mul_nonneg ht.le (Real.sqrt_nonneg (v^2+z.im^2))]
theorem bpos (z:ℂ) (x l:ℝ) (hl:0<l) : beta z x l = sig z.im (x/l-(1-z.re)) := by
 have hr : x-l*(1-z.re)=l*(x/l-(1-z.re)) := by field_simp
 rw [beta,vnre,scaleNorm z x l _ l hl hr rfl,hr]; unfold sig
 exact mul_div_mul_left _ _ hl.ne'
theorem bneg (z:ℂ) (x:ℝ) : beta z x (-h)=B2 z.im (1-z.re) x := by
 have hr:x-(-h)*(1-z.re)=h*(x/h+(1-z.re)) := by field_simp [h_pos.ne']; ring
 rw [beta,vnre,scaleNorm z x (-h) _ h h_pos hr (by ring),hr]; unfold B2 sig
 exact mul_div_mul_left _ _ h_pos.ne'
theorem betaL (z:ℂ) (x:ℝ) (k:I) : beta z x (L k) =
 if k=0 then B0 z.im (1-z.re) x else if k=1∨k=4 then B1 z.im (1-z.re) x else B2 z.im (1-z.re) x := by
 unfold L; split_ifs
 · exact bpos _ _ _ (by norm_num)
 · exact bpos _ _ _ p_pos
 · exact bneg _ _
theorem betaSum (z:ℂ) (x:ℝ) : (∑k:I,beta z x (L k))=station z.im (1-z.re) x := by
 rw [sum5]; simp only [betaL,station]; norm_num; ring
theorem betaMu (z:ℂ) (hs:z.im≠0) (d:ℝ) (hd:0<d) (hx:0<x) (de:d=1-z.re)
 (st:station z.im d x=0) : 0< ∑k:I,M k*beta z x (L k) := by
 set A:=B0 z.im d x
 set B:=B1 z.im d x
 set C:=B2 z.im d x
 have eqn:A+2*B+2*C=0:=st
 have ce:0<C:=sig_pos (add_pos (div_pos hx h_pos) hd)
 have ab:-C≤A:=Bbound hs hx.le
 have ep : 0<A+2*p*C := by nlinarith [mul_pos (by linarith [pBound.1]:0<2*p-1) ce]
 have ts : 0<(2+h)*(A+2*p*C) := mul_pos (by linarith [h_pos]) ep
 have ident : (∑k:I,M k*beta z x (L k))=2*A-2*h*B+2*p*C := by
  rw [sum5]; simp only [betaL,←de]; norm_num [M,L,show (2:I)*3=1 by decide,show (2:I)*4=3 by decide,show (2:I)*2=4 by decide,show (2:I)*1=2 by decide]
  dsimp [A,B,C]; ring
 rw [ident]
 have hph := pBound.2.2.2.2.1
 have hdef : h=p+1 := rfl
 have alg : 2*A-2*h*B+2*p*C=(2+h)*(A+2*p*C) := by
  linear_combination -h*eqn -2*C*hph + 2*C*hdef
 linarith
end S5
