import OpenLift
namespace Nielsen.Witness
open Filter Topology Matrix
open scoped Matrix
noncomputable section
def yyArc (r t:ℝ):ℝ:=Real.sqrt (2*r*t-t^2)
def X (p:Bool)(r t:ℝ):ℝ:=if p then r-t else -(r-t)
def Z (p:Bool)(r t:ℝ):ℂ:=⟨X p r t,yyArc r t⟩
def aa (p:Bool)(r t:ℝ):ℝ:=if p then 1-(r-t)-Real.sqrt 3*yyArc r t else 1-2*(r-t)
def bb (p:Bool)(r t:ℝ):ℝ:=if p then 1-(r-t)+Real.sqrt 3*yyArc r t else 1+(r-t)-Real.sqrt 3*yyArc r t
def cc (p:Bool)(r t:ℝ):ℝ:=if p then 1+2*(r-t) else 1+(r-t)+Real.sqrt 3*yyArc r t
def A2 (r c:ℝ):ℝ:=c^2-3*c+3*(1-r^2)
def Q3 (r c:ℝ):ℝ:=c^3-3*c^2+3*(1-r^2)*c
def Prog (r:ℝ)(p:Bool):Prop:=0<r ∧ r<1/2 ∧ (if p then r≤1/4 else 1/4<r)
def propAt (r:ℝ)(p:Bool)(t:ℝ):Prop:=
 Realized (Z p r t) (Z p r t) (Z p r t) ∧
 0<aa p r t ∧ 0<(2*(aa p r t)^2+bb p r t*cc p r t)/3-aa p r t*bb p r t ∧
 0<3*(r-t)-Real.sqrt 3*yyArc r t ∧ (p=false → cc p r t<3/2)

theorem eq_good {a:ℝ} (lo:-(1/2)<a) (hi:a<1):Good a a a:=by
 have h:(1-a)^2*(1+2*a)>0:=mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
 constructor
 · nlinarith [mul_pos (show 0<1-a by linarith) (show 0<1+a by linarith)]
 · unfold disc;nlinarith

theorem arc_eventually {r:ℝ}{p:Bool}(H:Prog r p):∀ᶠ t in 𝓝 (0:ℝ),propAt r p t:=by
 obtain ⟨hr,hu,branch⟩:=H
 have Y:Continuous (yyArc r):=by unfold yyArc;fun_prop
 have hy0:yyArc r 0=0:=by simp [yyArc]
 have A:Continuous (aa p r):=by cases p <;> unfold aa <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> fun_prop
 have B:Continuous (bb p r):=by cases p <;> unfold bb <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> fun_prop
 have C:Continuous (cc p r):=by cases p <;> unfold cc <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> fun_prop
 have R:Continuous (X p r):=by cases p <;> unfold X <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> fun_prop
 have G:Good (X p r 0) (X p r 0) (X p r 0):=by
  apply eq_good <;> cases p <;> simp [X] <;> linarith
 have I:Tendsto (fun t=>(Z p r t).im) (𝓝 0) (𝓝 0):=by
  change Tendsto (yyArc r) _ _;simpa only [hy0] using Y.continuousAt (x:=0) |>.tendsto
 have R0:=lift_local G (Z p r) (Z p r) (Z p r) R.continuousAt.tendsto I R.continuousAt.tendsto I R.continuousAt.tendsto I
 have apos:0<aa p r 0:=by cases p <;> simp [aa,hy0] <;> linarith
 have dp:0<(2*(aa p r 0)^2+bb p r 0*cc p r 0)/3-aa p r 0*bb p r 0:=by
  cases p
  · change 1/4<r at branch
    simp [aa,bb,cc,hy0];nlinarith [mul_pos hr (show 0<5*r-1 by linarith)]
  · simp [aa,bb,cc,hy0];nlinarith [mul_pos hr (show 0<1-r by linarith)]
 have DD:Continuous (fun t=>(2*(aa p r t)^2+bb p r t*cc p r t)/3-aa p r t*bb p r t):=by fun_prop
 have T:Continuous (fun t=>3*(r-t)-Real.sqrt 3*yyArc r t):=by fun_prop
 have tp:0<3*(r-0)-Real.sqrt 3*yyArc r 0:=by rw [hy0];linarith
 have eC:∀ᶠ t:ℝ in 𝓝 0, p=false→cc p r t<3/2:=by
  cases p
  · have h:cc false r 0<3/2:=by simp [cc,hy0];linarith
    exact (C.continuousAt.tendsto.eventually_lt_const h).mono (fun i hi _=>hi)
  · exact Filter.Eventually.of_forall (fun _ h=>by contradiction)
 exact R0.and ((A.continuousAt.tendsto.eventually_const_lt apos).and
   ((DD.continuousAt.tendsto.eventually_const_lt dp).and
      ((T.continuousAt.tendsto.eventually_const_lt tp).and eC)))

theorem arc_interior {r t:ℝ}(hr:0<r)(ht:0<t)(small:t<r/4):
 0<yyArc r t ∧ (yyArc r t)^2=2*r*t-t^2 ∧ 0<r-t ∧
 t<Real.sqrt 3*yyArc r t := by
 have hd:0<2*r*t-t^2:=by nlinarith [mul_pos ht (show 0<2*r-t by linarith)]
 have Y:0<yyArc r t:=Real.sqrt_pos.mpr hd
 have YY:(yyArc r t)^2=2*r*t-t^2:=Real.sq_sqrt hd.le
 have S:0<Real.sqrt 3:=by positivity
 have sq:(Real.sqrt 3*yyArc r t)^2=3*(2*r*t-t^2):=by
  rw [mul_pow,Real.sq_sqrt (by norm_num),YY]
 have v: t^2<(Real.sqrt 3*yyArc r t)^2 := by rw [sq];nlinarith [mul_pos ht (show 0<6*r-4*t by linarith)]
 exact ⟨Y,YY,by linarith,(sq_lt_sq₀ ht.le (mul_pos S Y).le).mp v⟩

def Pt (r c:ℝ):Prop:= ∃ (z:ℂ) (a b:ℝ), Realized z z z ∧ Complex.normSq z=r^2 ∧ (z^3).im≠0 ∧
 0<a ∧ a<b ∧ b<c ∧ 1+r≤c ∧ c<3/2 ∧
 a+b+c=3 ∧ a*b+b*c+c*a=3*(1-r^2) ∧
 min (a*b) ((2*a^2+b*c)/3)=A2 r c ∧ a*b*c=Q3 r c ∧
 1-3*r^2+2*(z^3).re=Q3 r c

theorem physical_point {r t:ℝ}{p:Bool}(reg:Prog r p) (ht:0<t) (small:t<r/4)
 (H:propAt r p t): Pt r (cc p r t) :=by
 obtain ⟨hr,hu,br⟩:=reg
 obtain ⟨Y,YY,hx,hy⟩:=arc_interior hr ht small
 obtain ⟨Realiz,pos,diff,order,cneg⟩:=H
 have sq3:(Real.sqrt 3)^2=3:=Real.sq_sqrt (by norm_num)
 have sqy:(Real.sqrt 3*yyArc r t)^2=3*(2*r*t-t^2):=by rw [mul_pow,sq3,YY]
 have YS:0<Real.sqrt 3*yyArc r t:=by positivity
 have imnz:0<3*(r-t)^2-(yyArc r t)^2:= by
  rw [YY];nlinarith [mul_pos (show 0<r-2*t by linarith) (show 0<3*r-2*t by linarith)]
 have modsq:Complex.normSq (Z p r t)=r^2:=by
  cases p <;> simp [Z,X,Complex.normSq_apply] <;> nlinarith
 have imag:(Z p r t ^3).im≠0:=by
  have e:(Z p r t ^3).im=yyArc r t*(3*(r-t)^2-(yyArc r t)^2):=by
   cases p <;> simp [Z,X,pow_succ,Complex.mul_re,Complex.mul_im] <;> ring
  rw [e];exact (mul_pos Y imnz).ne'
 have ord:aa p r t<bb p r t ∧ bb p r t<cc p r t ∧ 1+r≤cc p r t ∧ cc p r t<3/2:=by
  cases p
  · dsimp [aa,bb,cc] at order ⊢
    exact ⟨by linarith,by linarith,by linarith,cneg rfl⟩
  · change r≤1/4 at br
    dsimp [aa,bb,cc]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
 have TV:aa p r t+bb p r t+cc p r t=3:=by cases p <;> simp [aa,bb,cc] <;> ring
 have TV2:aa p r t*bb p r t+bb p r t*cc p r t+cc p r t*aa p r t=3*(1-r^2):=by
  cases p <;> dsimp [aa,bb,cc] <;> nlinarith only [sqy]
 have pair:aa p r t*bb p r t=A2 r (cc p r t):=by
  unfold A2;nlinarith only [TV2,congrArg (fun v:ℝ=>v*cc p r t) TV]
 have tr2: aa p r t*bb p r t*cc p r t=Q3 r (cc p r t):=by rw [pair];unfold A2 Q3;ring
 refine ⟨Z p r t,aa p r t,bb p r t,Realiz,modsq,imag,pos,ord.1,ord.2.1,ord.2.2.1,ord.2.2.2,TV,TV2,?_,tr2,?_⟩
 · rw [min_eq_left (by linarith)];exact pair
 · rw [←tr2]
   cases p
   all_goals dsimp [Z,X,aa,bb,cc]
   all_goals simp [pow_succ,Complex.mul_re,Complex.mul_im]
   all_goals nlinarith only [sqy,YY,congrArg (fun v:ℝ=>v*(r-t)) sqy,congrArg (fun v:ℝ=>v*(r-t)) YY]
#print axioms eq_good
#print axioms arc_eventually
#print axioms arc_interior
#print axioms physical_point
end
end Nielsen.Witness
