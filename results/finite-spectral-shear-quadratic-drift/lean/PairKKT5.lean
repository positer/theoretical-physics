import PairSupport5
open scoped BigOperators
noncomputable section
namespace S5
theorem support (b q:ℂ) (hn:0<‖b‖) :
 ‖b‖ + (b.re/‖b‖)*q.re + (b.im/‖b‖)*q.im ≤ ‖b+q‖ := by
 have H := Complex.re_le_norm ((star b)*(b+q))
 rw [norm_mul,norm_star] at H
 simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.add_im] at H
 have hs := Complex.sq_norm b; rw [Complex.normSq_apply] at hs
 field_simp [hn.ne']; nlinarith only [H,hs]
theorem strictX (b:ℂ) (hb:b.im≠0) (t:ℝ) (ht:t≠0) :
 ‖b‖+(b.re/‖b‖)*t < ‖b+(t:ℂ)‖ := by
 have hn:0<‖b‖:=norm_pos_iff.mpr (fun h=>by rw [h] at hb; exact hb rfl)
 have e1:=Complex.sq_norm b; have e2:=Complex.sq_norm (b+(t:ℂ))
 simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero] at e1 e2
 have sqId : (‖b‖*‖b+(t:ℂ)‖)^2-(‖b‖^2+b.re*t)^2=(b.im*t)^2 := by
  rw [mul_pow,e1,e2]; ring
 have hp:=sq_pos_of_ne_zero (mul_ne_zero hb ht)
 have ha : ‖b‖^2+b.re*t < ‖b‖*‖b+(t:ℂ)‖ := by
  nlinarith only [sqId,hp,mul_nonneg hn.le (norm_nonneg (b+(t:ℂ)))]
 field_simp [hn.ne']; linarith only [ha]
def tau (z:ℂ) (x:ℝ) (k:I) := L k*(beta z x (L k)*z.re + perp z x (L k)*z.im)
theorem tauSum (z:ℂ) (hz:‖z‖=1) (hs:z.im≠0) (x:ℝ) (hx:0<x)
 (hd:0<1-z.re) (st:station z.im (1-z.re) x=0) : 0<∑k:I,tau z x k := by
 let d:=1-z.re
 let w (k:I):=1/‖vn z x (L k)‖
 let V:=∑k:I,w k
 let B:=∑k:I,L k*w k
 let T:=∑k:I,(L k)^2*w k
 have wpos (k:I):0<w k:=one_div_pos.mpr (vnpos z hs x _ (Lne k))
 have hv : 0<V := Finset.sum_pos (fun k _=>wpos k) Finset.univ_nonempty
 have hunit:=Complex.sq_norm z; rw [hz, Complex.normSq_apply] at hunit
 have betaW (k:I): beta z x (L k) = x*w k-d*(L k*w k) := by unfold beta w d; rw [vnre]; ring
 have hst: x*V - d*B=0 := by
  have H:=betaSum z x; rw [st] at H; simp only [betaW,Finset.sum_sub_distrib,←Finset.mul_sum] at H; exact H
 have tauW (k:I):tau z x k = x*z.re*(L k*w k)+d*((L k)^2*w k) := by
  unfold tau beta perp; rw [vnre,vnim]; unfold w d; field_simp [(vnpos z hs x _ (Lne k)).ne']
  linear_combination -(L k)^2*hunit
 have e : (∑k:I,tau z x k) = x*z.re*B+d*T := by simp only [tauW,Finset.sum_add_distrib,←Finset.mul_sum]; rfl
 have var : 0≤d^2*T-2*d*x*B+x^2*V := by
  have H:=Finset.sum_nonneg (s:=Finset.univ) (fun k _=>mul_nonneg (sq_nonneg (d*L k-x)) (wpos k).le)
  have alg (k:I): (d*L k-x)^2*w k=d^2*((L k)^2*w k)-2*d*x*(L k*w k)+x^2*w k:=by ring
  simp only [alg, Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at H;exact H
 have cp: -1<z.re := by nlinarith only [hunit,sq_pos_of_ne_zero hs,sq_nonneg (z.re+1)]
 have hd' : 0<d:=hd
 have hb : 0 < (1+z.re)*x^2*V := mul_pos (mul_pos (by linarith) (sq_pos_of_pos hx)) hv
 rw [e]; apply pos_of_mul_pos_left (b:=d) _ hd'.le
 nlinarith only [var,hb,mul_eq_zero_of_left hst (x*z.re),mul_eq_zero_of_left hst x]
theorem kktMargin (z:ℂ) (hz:‖z‖=1) (hs:z.im≠0) (x:ℝ) (hx:0<x)
 (hd:0<1-z.re) (st:station z.im (1-z.re) x=0) (X t y:ℝ) :
 J z x 0 0+(∑k:I,tau z x k)*t+(∑k:I,M k*beta z x (L k))*y ≤ J z X t y := by
 have lo (k:I) :
 ‖vn z x (L k)‖+beta z x (L k)*(X-x)+tau z x k*t+M k*beta z x (L k)*y ≤ ‖vn3 z X t y k‖ := by
  let b:=vn z x (L k)
  let q:ℂ:=((X-x:ℝ):ℂ)+(L k:ℝ)*(t:ℂ)*z+(M k:ℝ)*(y:ℂ)
  have eq : b+q=vn3 z X t y k := by dsimp [b,q,vn,vn3]; push_cast; ring
  have H:=support b q (vnpos z hs x _ (Lne k)); rw [eq] at H
  convert H using 1
  dsimp only [tau,beta,perp,b,q]; simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]; ring
 have H:=Finset.sum_le_sum (s:=Finset.univ) (fun k _=>lo k)
 simp only [Finset.sum_add_distrib,←Finset.sum_mul,betaSum,st,zero_mul,add_zero] at H
 unfold J; simpa only [vn3,Complex.ofReal_zero,mul_zero,zero_mul,add_zero] using H
theorem scalarStrict (z:ℂ) (hs:z.im≠0) (x X:ℝ) (st:station z.im (1-z.re) x=0) (H:X≠x) :
 J z x 0 0<J z X 0 0 := by
 have one (k:I):‖vn z x (L k)‖+beta z x (L k)*(X-x) < ‖vn z X (L k)‖ := by
  have hr:(vn z x (L k)).im≠0:=by rw [vnim]; exact mul_ne_zero (Lne k) hs
  have ha:=strictX (vn z x (L k)) hr (X-x) (sub_ne_zero.mpr H)
  have he : vn z x (L k)+((X-x:ℝ):ℂ)=vn z X (L k) := by unfold vn; push_cast;ring
  rw [he] at ha; exact ha
 have hh:=Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty (fun k _=>one k)
 simp only [Finset.sum_add_distrib,←Finset.sum_mul,betaSum,st,zero_mul,add_zero] at hh
 simpa only [J,vn3,Complex.ofReal_zero,mul_zero,zero_mul,add_zero] using hh
def Min3 (z:ℂ) (x:ℝ) : Prop := ∀(X t y:ℝ),0≤X→0≤t→0≤y→
 (J z x 0 0≤J z X t y ∧ (J z X t y=J z x 0 0 → X=x ∧ t=0 ∧ y=0))
theorem kkt (z:ℂ) (hz:‖z‖=1) (hs:z.im≠0) (x:ℝ) (hx:0<x)
 (hd:0<1-z.re) (st:station z.im (1-z.re) x=0) : Min3 z x := by
 intro X t y hX ht hy
 have Hb:=kktMargin z hz hs x hx hd st X t y
 have Ht:=tauSum z hz hs x hx hd st
 have Hy:=betaMu (x:=x) z hs (1-z.re) hd hx rfl st
 have htt:=mul_nonneg Ht.le ht
 have hyy:=mul_nonneg Hy.le hy
 constructor
 · linarith only [Hb,htt,hyy]
 intro eq
 have zt:t=0:=by by_contra hn; linarith only [Hb,eq,hyy,mul_pos Ht (lt_of_le_of_ne ht (Ne.symm hn))]
 have zy:y=0:=by by_contra hn; linarith only [Hb,eq,htt,mul_pos Hy (lt_of_le_of_ne hy (Ne.symm hn))]
 subst t y; refine ⟨?_,rfl,rfl⟩; by_contra nx; linarith only [eq,scalarStrict z hs x X st nx]
end S5
