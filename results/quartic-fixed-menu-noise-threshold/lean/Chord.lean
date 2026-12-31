import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
noncomputable section
namespace SACQChord

def D (A s k g : ℝ) := (-A/(g+k)+s/(g+k)^2)-(-A/g+s/g^2)
def C (k a b : ℝ) := k*(b-a)*(a+b+k)/(a*(a+k)*b*(b+k))
def phi (k a b : ℝ) := 1/a+1/(a+k)+1/b+1/(b+k)-2/(a+b+k)

theorem diff (A s k a b : ℝ) (hk : 0<k) (ha : 0<a) (hb : 0<b) :
    D A s k b-D A s k a=C k a b*(s*phi k a b-A) := by
  have h1 : 0<a+k := by positivity
  have h2 : 0<b+k := by positivity
  have h3 : 0<a+b+k := by positivity
  unfold D C phi
  field_simp [ha.ne',hb.ne',h1.ne',h2.ne',h3.ne']; ring

theorem phiDiff (k a b c : ℝ) (hk : 0<k) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    phi k a b - phi k b c = (c-a)*(1/(a*c)+1/((a+k)*(c+k))-2/((a+b+k)*(b+c+k))) := by
  have h1 : 0<a+k := by positivity
  have h2 : 0<b+k := by positivity
  have h3 : 0<c+k := by positivity
  have h4 : 0<a+b+k := by positivity
  have h5 : 0<b+c+k := by positivity
  unfold phi; field_simp [ha.ne',hb.ne',hc.ne',h1.ne',h2.ne',h3.ne',h4.ne',h5.ne']; ring

theorem phiAntitone (k a b c : ℝ) (hk : 0<k) (ha : 0<a) (hab : a≤b) (hbc : b≤c) :
    phi k b c ≤ phi k a b := by
  have hb:=lt_of_lt_of_le ha hab
  have hc:=lt_of_lt_of_le hb hbc
  have h1 : a*c≤(a+b+k)*(b+c+k) := by
    apply mul_le_mul (by linarith : a≤a+b+k) (by linarith : c≤b+c+k) hc.le
    positivity
  have h2 : (a+k)*(c+k)≤(a+b+k)*(b+c+k) := by
    apply mul_le_mul (by linarith : a+k≤a+b+k) (by linarith : c+k≤b+c+k) <;> positivity
  have z1 := one_div_le_one_div_of_le (mul_pos ha hc) h1
  have z2 := one_div_le_one_div_of_le (by positivity : 0<(a+k)*(c+k)) h2
  have v : 0≤1/(a*c)+1/((a+k)*(c+k))-2/((a+b+k)*(b+c+k)) := by
    simp only [div_eq_mul_inv] at z1 z2 ⊢
    linarith only [z1,z2]
  apply sub_nonneg.mp
  rw [phiDiff k a b c hk ha hb hc]
  exact mul_nonneg (sub_nonneg.mpr (hab.trans hbc)) v

theorem chordMin (A s k a b c : ℝ) (hs : 0≤s) (hk : 0<k) (ha : 0<a)
    (hab : a≤b) (hbc : b≤c) :
    min (D A s k a) (D A s k c) ≤ D A s k b := by
  rcases hab.eq_or_lt with ab|ab
  · rw [ab]; exact min_le_left _ _
  rcases hbc.eq_or_lt with bc|bc
  · rw [bc]; exact min_le_right _ _
  by_cases good : D A s k a ≤ D A s k b
  · exact (min_le_left _ _).trans good
  have hb:=ha.trans ab
  have hc:=hb.trans bc
  have lower : D A s k b-D A s k a<0 := sub_neg.mpr (lt_of_not_ge good)
  rw [diff A s k a b hk ha hb] at lower
  have p : 0<C k a b := by have hh := sub_pos.mpr ab; unfold C; positivity
  have q : 0<C k b c := by have hh := sub_pos.mpr bc; unfold C; positivity
  have lhs: s*phi k a b - A<0 := by
    by_contra! hn; exact (not_lt_of_ge (mul_nonneg p.le hn)) lower
  have dec := mul_le_mul_of_nonneg_left (phiAntitone k a b c hk ha ab.le bc.le) hs
  have top : s*phi k b c - A<0 := by linarith only [lhs,dec]
  have step := mul_neg_of_pos_of_neg q top
  rw [←diff A s k b c hk hb hc] at step
  exact (min_le_right _ _).trans (sub_neg.mp step).le

/-- The true free-variable part of an expected quartic is (Bτ+Aτ²)/4. -/
def tau (z g : ℝ) := z-1/g
def obs (B A t : ℝ) := (B*t+A*t^2)/4
def gap (z B A k g : ℝ) := obs B A (tau z (g+k))-obs B A (tau z g)

theorem actualGap (z B A k g : ℝ) (hk : 0<k) (hg : 0<g) :
    4*gap z B A k g=D (B+2*z*A) A k g := by
  have hn : 0<g+k := by positivity
  unfold gap obs tau D; field_simp [hg.ne',hn.ne']; ring

theorem actualEndpoint (z B A k a b c : ℝ) (hA : 0≤A) (hk : 0<k)
    (ha : 0<a) (hab : a≤b) (hbc : b≤c) :
    min (gap z B A k a) (gap z B A k c) ≤ gap z B A k b := by
  have hb:=lt_of_lt_of_le ha hab
  have hc:=lt_of_lt_of_le hb hbc
  have h := chordMin (B+2*z*A) A k a b c hA hk ha hab hbc
  rw [←actualGap z B A k a hk ha, ←actualGap z B A k b hk hb,
      ←actualGap z B A k c hk hc] at h
  rcases (le_total (gap z B A k a) (gap z B A k c)) with l|r
  · rw [min_eq_left l]; rw [min_eq_left (by linarith only [l])] at h; linarith only [h]
  · rw [min_eq_right r]; rw [min_eq_right (by linarith only [r])] at h; linarith only [h]

#print axioms diff
#print axioms phiDiff
#print axioms phiAntitone
#print axioms chordMin
#print axioms actualGap
#print axioms actualEndpoint
end SACQChord

