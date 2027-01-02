import NTag.Qutrit
namespace NTag.Qutrit.Res
noncomputable section
def sqc (t:ℝ) := 4/9+2*t+3*t^2
def c (t:ℝ) := Real.sqrt (sqc t)
def spec (t:ℝ) := max 1 (max ((1+c t)/2) (7/9+t))
def dc (t:ℝ) := (7/3+3*t)*(1/3-3*t)/3
def e2 (x y z:ℝ) := x*y+x*z+y*z
def cub (t l x y z:ℝ) := l^3-l^2+l*(1-sqc t)*e2 x y z - dc t*x*y*z
theorem csq {t:ℝ} (ht:0≤t) : c t ^2=sqc t :=
  Real.sq_sqrt (by unfold sqc; positivity)
private theorem s_aux {x y z:ℝ} (h:x≥y) (k:y≥z) (hz:0≤z) :
  0 ≤ x*(x-y)*(x-z)+y*(y-x)*(y-z)+z*(z-x)*(z-y) := by
  have h1:=mul_nonneg (sq_nonneg (x-y)) (show 0≤x+y-z by linarith)
  have h2:=mul_nonneg (mul_nonneg hz (show 0≤x-z by linarith)) (show 0≤y-z by linarith)
  linarith only [show x*(x-y)*(x-z)+y*(y-x)*(y-z)+z*(z-x)*(z-y)=(x-y)^2*(x+y-z)+z*(x-z)*(y-z) by ring,h1,h2]
private theorem schur3 {x y z:ℝ} (hx:0≤x) (hy:0≤y) (hz:0≤z):
  0≤x*(x-y)*(x-z)+y*(y-x)*(y-z)+z*(z-x)*(z-y) := by
  rcases le_total x y with h|h <;> rcases le_total y z with k|k <;> rcases le_total x z with j|j
  all_goals first
    | nlinarith only [s_aux h k hz]
    | nlinarith only [s_aux k h hx]
    | nlinarith only [s_aux j k hy]
    | nlinarith only [s_aux k j hx]
    | nlinarith only [s_aux j h hy]
    | nlinarith only [s_aux h j hz]





theorem det_pos {t l x y z:ℝ} (ht:0≤t) (hh:spec t<l) (hx:0≤x) (hy:0≤y) (hz:0≤z) (hs:x+y+z=1) :
    0<cub t l x y z := by
  have h1:1<l:=lt_of_le_of_lt (le_max_left _ _) hh
  have h2:(1+c t)/2<l:=lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hh
  have h3:7/9+t<l:=lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hh
  let a:=1-4*e2 x y z+9*x*y*z
  let b:=4*(e2 x y z-9*x*y*z)
  let d:=27*x*y*z
  have ha:0≤a := by
    have H:=schur3 hx hy hz
    have E:(x+y+z)^3-4*(x+y+z)*e2 x y z+9*x*y*z=x*(x-y)*(x-z)+y*(y-x)*(y-z)+z*(z-x)*(z-y) := by unfold e2; ring
    rw [hs] at E
    dsimp [a]; linarith
  have hb:0≤b := by
    have E:(x+y+z)*e2 x y z-9*x*y*z=x*(y-z)^2+y*(z-x)^2+z*(x-y)^2:=by unfold e2;ring
    rw [hs,one_mul] at E
    dsimp [b];rw [E];positivity
  have hd:0≤d:=by dsimp [d];positivity
  have S:a+b+d=1:=by dsimp [a,b,d];ring
  let P:=l^2*(l-1)
  let Q:=l*(l-(1+c t)/2)*(l-(1-c t)/2)
  let R:=(l-(7/9+t))*(l-(1/9-t))*(l-1/9)
  have hp:0<P:=by dsimp [P];positivity
  have hq:0<Q:=by
    have hc:0≤c t:=Real.sqrt_nonneg _
    dsimp [Q];exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hr:0<R:=by dsimp [R];exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have e:cub t l x y z = a*P+b*Q+d*R := by
    dsimp [cub,a,b,d,P,Q,R,dc,e2,sqc]
    have h:=csq ht; unfold sqc at h
    ring_nf
    rw [h]
    ring
  rw [e]
  rcases ha.eq_or_lt with ha|ha
  · rw [←ha,zero_mul,zero_add]
    rcases hb.eq_or_lt with hb|hb
    · have hd':0<d:=by linarith
      rw [←hb,zero_mul,zero_add];exact mul_pos hd' hr
    · exact add_pos_of_pos_of_nonneg (mul_pos hb hq) (mul_nonneg hd hr.le)
  · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos ha hp) (mul_nonneg hb hq.le)) (mul_nonneg hd hr.le)
end
end NTag.Qutrit.Res
