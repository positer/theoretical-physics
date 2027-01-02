import Sharp
open SACQHardware
noncomputable section
namespace SACQHardware
def zm (v : ℝ) := (v^3+v-(1-v^2))/2
def zp (v : ℝ) := (v^3+v+(1-v^2))/2
def zc (v : ℝ) := (1-v^2)*(1-v^4)^2
def z0 (v : ℝ) := -2*v*(3*v^6+v^4+v^2-1)
def z1 (v : ℝ) := -(v^2-3)*(v^2+1)*(v^3-v^2+v+1)*(v^3+v^2+v-1)
def z2 (v : ℝ) := 2*v*(v-1)*(v+1)*(3*v^4+4*v^2+5)
def z3 (v : ℝ) := 4*(v^2+1)*(1-3*v^2)
def z4 (v : ℝ) := 8*v
def zraw (v x : ℝ) := q (z0 v) (z1 v) (z2 v) (z3 v) (z4 v) x
theorem zFactor (v x : ℝ) :
  zc v - zraw v x = (1-x)*(x-zm v)^2*(8*v*x + 4*(1+2*v^3-v^4)) ∧
  zc v + zraw v x = (1+x)*(x-zp v)^2*(8*v*x + 4*(1-2*v^3-v^4)) := by
  unfold zc zraw q z0 z1 z2 z3 z4 zm zp
  constructor <;> ring

private theorem zposit (v : ℝ) (v0 : 0≤v) (v2 : 0≤1-2*v-v^2) :
    v≤1/2 ∧ 0<1-v^2 ∧ 0<zc v := by
  have le : v ≤ 1/2 := by nlinarith [sq_nonneg v]
  have q2 : 0<1-v^2 := by nlinarith [mul_nonneg (show 0≤1/2-v by linarith) (show 0≤1/2+v by linarith)]
  have q4 : 0<1-v^4 := by
    nlinarith only [mul_pos q2 (show 0<1+v^2 by positivity)]
  exact ⟨le, q2, mul_pos q2 (sq_pos_of_pos q4)⟩

theorem zContinuousHardware (v : ℝ) (v0 : 0≤v) (v2 : 0≤1-2*v-v^2) :
  hw (z0 v/zc v) (z1 v/zc v) (z2 v/zc v) (z3 v/zc v) (z4 v/zc v) := by
  obtain ⟨lv,q2,hc⟩ := zposit v v0 v2
  intro x xl xu
  have zscale : q (z0 v/zc v) (z1 v/zc v) (z2 v/zc v) (z3 v/zc v) (z4 v/zc v) x = zraw v x/zc v := by unfold zraw q; ring
  have bl : 0 ≤ 8*v*x+4*(1-2*v^3-v^4) := by
    nlinarith only [mul_nonneg v0 (show 0≤x+1 by linarith),mul_nonneg (show 0≤1+v^2 by positivity) v2]
  have bu : 0 ≤ 8*v*x+4*(1+2*v^3-v^4) := by nlinarith [pow_nonneg v0 3]
  have PL := mul_nonneg (mul_nonneg (show 0≤1+x by linarith) (sq_nonneg (x-zp v))) bl
  have PU := mul_nonneg (mul_nonneg (show 0≤1-x by linarith) (sq_nonneg (x-zm v))) bu
  rw [←(zFactor v x).1] at PU
  rw [←(zFactor v x).2] at PL
  rw [zscale, abs_div, abs_of_pos hc, div_le_one hc]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem zRawAlternates (v : ℝ) :
    zraw v (-1) = -zc v ∧ zraw v (zm v)=zc v ∧
    zraw v (zp v) = -zc v ∧ zraw v 1=zc v := by
  constructor
  · linarith [(zFactor v (-1)).2]
  constructor
  · linarith [(zFactor v (zm v)).1]
  constructor
  · linarith [(zFactor v (zp v)).2]
  · linarith [(zFactor v 1).1]

theorem fourPoint (c d e B A l u : ℝ) (l0 : -1<l) (lu : l<u) (u1 : u<1) :
    B+(l+u)*A =
      -q c d e B A (-1)/(2*(1+l)*(1+u))
       +q c d e B A l/((1+l)*(u-l)*(1-l))
       -q c d e B A u/((1+u)*(u-l)*(1-u))
       +q c d e B A 1/(2*(1-l)*(1-u)) := by
  have n1 : 1+l≠0 := by linarith
  have n2 : 1+u≠0 := by linarith
  have n3 : 1-l≠0 := by linarith
  have n4 : 1-u≠0 := by linarith
  have n5 : u-l≠0 := by linarith
  unfold q; field_simp [n1,n2,n3,n4,n5]; ring

/-- Every admissible quartic's directional support is dominated by the explicit
alternating polynomial at the same v; no assumption of best approximation. -/
theorem zSupports (v : ℝ) (v0 : 0≤v) (v2 : 0≤1-2*v-v^2)
    (c d e B A : ℝ) (h : hw c d e B A) :
    B+(v+v^3)*A ≤ (z3 v+(v+v^3)*z4 v)/zc v := by
  obtain ⟨lv,vv,hc⟩ := zposit v v0 v2
  have b3 : v^3 ≤ v^2 := by nlinarith [mul_nonneg (sq_nonneg v) (show 0≤1-v by linarith)]
  have l0 : -1 < zm v := by unfold zm; nlinarith [pow_nonneg v0 3,sq_nonneg v]
  have u1 : zp v < 1 := by unfold zp; linarith
  have lu : zm v < zp v := by unfold zm zp; linarith
  have p1 : 0<2*(1+zm v)*(1+zp v) := mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have p2 : 0<(1+zm v)*(zp v-zm v)*(1-zm v) := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have p3 : 0<(1+zp v)*(zp v-zm v)*(1-zp v) := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have p4 : 0<2*(1-zm v)*(1-zp v) := mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have s : v+v^3=zm v+zp v := by unfold zm zp; ring
  let Z := q (z0 v/zc v) (z1 v/zc v) (z2 v/zc v) (z3 v/zc v) (z4 v/zc v)
  have scale (x : ℝ) : Z x=zraw v x/zc v := by dsimp [Z,zraw,q]; ring
  obtain ⟨eq0,eq1,eq2,eq3⟩ := zRawAlternates v
  have zero := abs_le.mp (h (-1) (by norm_num) (by norm_num))
  have one := abs_le.mp (h (zm v) l0.le (by linarith))
  have two := abs_le.mp (h (zp v) (by linarith) u1.le)
  have three := abs_le.mp (h 1 (by norm_num) (by norm_num))
  have a : -q c d e B A (-1) ≤ -Z (-1) := by rw [scale,eq0,neg_div,div_self hc.ne']; linarith [zero.1]
  have b : q c d e B A (zm v) ≤ Z (zm v) := by rw [scale,eq1,div_self hc.ne']; exact one.2
  have k : -q c d e B A (zp v) ≤ -Z (zp v) := by rw [scale,eq2,neg_div,div_self hc.ne']; linarith [two.1]
  have n : q c d e B A 1 ≤ Z 1 := by rw [scale,eq3,div_self hc.ne']; exact three.2
  calc
    _ = _ := by rw [s,fourPoint c d e B A (zm v) (zp v) l0 lu u1]
    _ ≤ -Z (-1)/(2*(1+zm v)*(1+zp v)) + Z (zm v)/((1+zm v)*(zp v-zm v)*(1-zm v))
      - Z (zp v)/((1+zp v)*(zp v-zm v)*(1-zp v)) + Z 1/(2*(1-zm v)*(1-zp v)) := by
      have aa := div_le_div_of_nonneg_right a p1.le
      have bb := div_le_div_of_nonneg_right b p2.le
      have kk := div_le_div_of_nonneg_right k p3.le
      have nn := div_le_div_of_nonneg_right n p4.le
      simp only [neg_div] at aa kk ⊢
      linarith only [aa,bb,kk,nn]
    _ = _ := by dsimp [Z]; rw [←fourPoint _ _ _ _ _ _ _ l0 lu u1,←s]; ring

#print axioms zFactor
#print axioms zContinuousHardware
#print axioms zRawAlternates
#print axioms fourPoint
#print axioms zSupports
end SACQHardware
