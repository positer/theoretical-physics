import SwitchNoise
open Filter Set
open scoped Topology
noncomputable section
namespace SACQTwoRead.FiniteNoise.Lower
theorem bothNear {p : ℝ → Prop} {x : ℝ} (h : ∀ᶠ y in 𝓝 x, p y) :
   (∃ a, a<x ∧ p a) ∧ (∃ b, x<b ∧ p b) := by
  obtain ⟨d,dp,hb⟩ := Metric.mem_nhds_iff.mp h
  constructor
  · refine ⟨x-d/2,by linarith,hb ?_⟩
    rw [Metric.mem_ball,Real.dist_eq,show x-d/2-x= -(d/2) by ring,abs_neg,abs_of_pos (by positivity)]
    linarith
  · refine ⟨x+d/2,by linarith,hb ?_⟩
    rw [Metric.mem_ball,Real.dist_eq,show x+d/2-x=d/2 by ring,abs_of_pos (by positivity)]
    linarith

open SACQClosed SACQBranch SACQOuter SACQHardware SACQChord SACQActual

theorem strictInteriorChord {z B A k a b c : ℝ} (hA : 0<A) (hk : 0<k) (ha : 0<a)
    (ab : a<b) (bc : b<c) (tie : SACQChord.gap z B A k a = SACQChord.gap z B A k c) :
    SACQChord.gap z B A k a < SACQChord.gap z B A k b := by
  have hb := ha.trans ab; have hc := hb.trans bc
  let w := B+2*z*A
  have mid : phi k b c < phi k a b := by
    rw [←sub_pos,phiDiff k a b c hk ha hb hc]
    apply mul_pos (sub_pos.mpr (ab.trans bc))
    have pd : 0<(a+b+k)*(b+c+k) := by positivity
    have p1 : a*c<(a+b+k)*(b+c+k) := by
      apply mul_lt_mul_of_pos_right (by linarith : a<a+b+k) hc |>.trans
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have p2 : (a+k)*(c+k)<(a+b+k)*(b+c+k) := by
      apply mul_lt_mul_of_pos_right (by linarith : a+k<a+b+k) (show 0<c+k by positivity) |>.trans
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have f1 := one_div_lt_one_div_of_lt (mul_pos ha hc) p1
    have f2 := one_div_lt_one_div_of_lt (show 0<(a+k)*(c+k) by positivity) p2
    simp only [div_eq_mul_inv] at f1 f2 ⊢; linarith only [f1,f2]
  have ca : 0<C k a b := by unfold C; have := sub_pos.mpr ab; positivity
  have cb : 0<C k b c := by unfold C; have := sub_pos.mpr bc; positivity
  have d1 := diff w A k a b hk ha hb
  have d2 := diff w A k b c hk hb hc
  have h1 := actualGap z B A k a hk ha
  have h2 := actualGap z B A k b hk hb
  have h3 := actualGap z B A k c hk hc
  change 4*_ = D w A k a at h1
  change 4*_ = D w A k b at h2
  change 4*_ = D w A k c at h3
  by_contra! no
  have le : A*phi k a b-w≤0 := by
    by_contra! fail
    linarith only [d1,h1,h2,no,mul_pos ca fail]
  have neg : A*phi k b c-w<0 := by linarith only [le,mul_lt_mul_of_pos_left mid hA]
  linarith only [d2,h2,h3,tie,no,mul_neg_of_pos_of_neg cb neg]

open ZLocal.Menu

theorem betaStrict {a b : ℝ} (aa : 0≤a) (ab : a<b) (bd : b≤2/5) : beta a<beta b := by
  have ka := ZLocal.kpos aa (ab.le.trans bd)
  have kb := ZLocal.kpos (aa.trans ab.le) bd
  have b2 := pow_le_pow_left₀ (aa.trans ab.le) bd 2
  have b4 := pow_le_pow_left₀ (aa.trans ab.le) bd 4
  norm_num at b2 b4
  have ab2 := pow_le_pow_left₀ aa ab.le 2
  have ab4 := pow_le_pow_left₀ aa ab.le 4
  have kk : ZLocal.K b ≤ ZLocal.K a := by
    unfold ZLocal.K
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) (by linarith) 2) (sq_nonneg _) (by linarith)
  unfold beta
  apply (div_lt_div_iff₀ ka kb).mpr
  nlinarith only [mul_le_mul_of_nonneg_left kk aa,mul_lt_mul_of_pos_right ab ka]

def ev (v m : ℝ) := (zB v+2*m*zA v)/4
theorem evSlope {v : ℝ} (h : 0≤v) (u : v≤2/5) (m : ℝ) :
    ev v m = slope (ZLocal.probe v h u) m := by
  rw [ZLocal.tangentAt]; unfold ev zB zA z3 z4 zc ZLocal.U ZLocal.K; ring

theorem gains {x y m : ℝ} (xl : 0≤x) (xu : x≤2/5) (yl : 0≤y) (yu : y≤2/5)
    (side : (y<x ∧ m<ZLocal.T y) ∨ (x<y ∧ ZLocal.T y<m)) :
    ev x m < ev y m := by
  have ge := (le_abs_self _).trans (ZLocal.abs_slope_le yl yu (ZLocal.probe x xl xu))
  have atx : ev x (ZLocal.T y) ≤ ev y (ZLocal.T y) := by
    rw [evSlope xl xu,evSlope yl yu,ZLocal.extremalAt]; exact ge
  have eq (v t : ℝ) (hl : 0≤v) (hu : v≤2/5) :
      ev v m-ev v t=beta v*(m-t) := by unfold ev beta zB zA z3 z4 zc ZLocal.K; ring
  have pos : 0<(beta y-beta x)*(m-ZLocal.T y) := by
    rcases side with ⟨h,k⟩ | ⟨h,k⟩
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (betaStrict yl h xu)) (sub_neg.mpr k)
    · exact mul_pos (sub_pos.mpr (betaStrict xl h yu)) (sub_pos.mpr k)
  nlinarith only [atx,eq y (ZLocal.T y) yl yu,eq x (ZLocal.T y) xl xu,pos]

#print axioms bothNear
#print axioms strictInteriorChord
#print axioms betaStrict
#print axioms evSlope
#print axioms gains
end SACQTwoRead.FiniteNoise.Lower
