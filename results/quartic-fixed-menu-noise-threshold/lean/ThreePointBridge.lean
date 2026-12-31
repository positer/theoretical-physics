import FiniteNoiseChord
import Mathlib.Analysis.Calculus.Deriv.Pow
noncomputable section
open Set Filter SACQHardware SACQTwoRead SACQTwoRead.ZLocal SACQTwoRead.ZLocal.Menu SACQTwoRead.FiniteNoise
open scoped Topology
namespace FiniteMenuPhase.ThreePointBridge
def lo : ℝ := 6/25
def hi : ℝ := 13/50
def x (v : ℝ) := 15/8-T v
def h (v : ℝ) := 3/4-T v
def j (v : ℝ) := (1-v^2)*(1-v^4)
def eps (v : ℝ) := h v*D v
def rad (v : ℝ) := SACQTwoRead.chord (T v) (h v)

theorem baseBounds {v : ℝ} (m : v∈Icc lo hi) :
    0 < v ∧ v<2/5 ∧ 1/10 < T v ∧ T v<3/20 ∧ 3/5 < h v ∧ h v<13/20 ∧
    17/10<x v ∧ x v<9/5 ∧ 0<j v ∧ 0<D v ∧ 0<eps v := by
  have vl := m.1; have vu := m.2
  unfold lo at vl; unfold hi at vu
  have z : 0<v := by linarith
  have t3 := pow_le_pow_left₀ z.le vu 3
  have t2 := pow_le_pow_left₀ z.le vu 2
  have t4 := pow_le_pow_left₀ z.le vu 4
  norm_num at t3 t2 t4
  have t0 : (1/10:ℝ)<T v := by unfold T; linarith [pow_nonneg z.le 3]
  have t1 : T v<(3/20:ℝ) := by unfold T; linarith
  have j0 : 0<j v := mul_pos (by linarith) (by linarith)
  have d0 : 0<D v := one_div_pos.mpr j0
  refine ⟨z,by linarith,t0,t1,?_,?_,?_,?_,j0,d0,mul_pos ?_ d0⟩ <;> simp only [h,x] <;> linarith

theorem edge_lower {ι : Type*} (P : ι→Probe) {v : ℝ} (m : v∈Icc lo hi) :
    rad v ≤ minimax P (eps v) := by
  obtain ⟨v0,vh,tl,tu,hl,hu,xl,xu,jp,dp,ep⟩ := baseBounds m
  have hh : 0≤h v := by linarith
  have ed : h v ≤ edge (T v) := by unfold edge h; rw [abs_of_nonneg (by linarith : 0≤T v)]
  obtain ⟨il,ir⟩ := (edge_iff hh).mpr ed
  have ok : closeFor P (eps v) (T v-h v) (T v+h v) := by
    intro i
    rw [exactSecant,abs_mul,abs_of_nonneg (by positivity : 0≤2*h v)]
    have hh' := mul_le_mul_of_nonneg_left (abs_slope_le v0.le vh.le (P i)) hh
    unfold slope at hh'; unfold eps; linarith
  have f := (minimax_iff P ep.le).mpr (le_refl (minimax P (eps v)))
  have g := (menuPairs P _ _).mp f _ _ il ir ok
  obtain ⟨_,g'⟩ := abs_le.mp g
  unfold rad; rw [← SACQTwoRead.gap _ _ il ir]
  linarith
theorem tDeriv (u : ℝ) : HasDerivAt T ((1+3*u^2)/2) u := by
  convert (((hasDerivAt_id u).add ((hasDerivAt_id u).pow 3)).div_const 2) using 1
  all_goals first | rfl | norm_num

theorem dDeriv {v : ℝ} (lv : 0<v) (hv : v<2/5) :
    HasDerivAt D (beta v*((1+3*v^2)/2)) v := by
  have p2 := pow_le_pow_left₀ lv.le hv.le 2
  have p4 := pow_le_pow_left₀ lv.le hv.le 4
  norm_num at p2 p4
  have a : (1-v^2)≠0 := by linarith
  have b : (1-v^4)≠0 := by linarith
  have d := ((hasDerivAt_const v (1:ℝ)).sub ((hasDerivAt_id v).pow 2)).mul
    ((hasDerivAt_const v (1:ℝ)).sub ((hasDerivAt_id v).pow 4))
  have f := (hasDerivAt_const v (1:ℝ)).div d (mul_ne_zero a b)
  convert f using 1
  all_goals first | rfl | (simp [beta,K]; field_simp [a,b]; ring)

theorem contactSlope {v σ : ℝ} (lv : 0<v) (hv : v<2/5) (p : Probe)
    (hs : σ=1 ∨ σ= -1) (eq : σ*slope p (T v)=D v) : σ*p.A/2 = beta v := by
  let f := fun a => D a-σ*slope p (T a)
  have min : IsLocalMin f v := by
    filter_upwards [Ioo_mem_nhds lv hv] with u hu
    exact (show f v≤f u by dsimp [f]; linarith only [signed_le_contact hu.1.le hu.2.le p hs,eq])
  have e : HasDerivAt (fun a => σ*slope p (T a)) (σ*p.A/2*((1+3*v^2)/2)) v := by
    convert ((((hasDerivAt_const v p.B).add (((tDeriv v).const_mul 2).mul_const p.A)).div_const 4).const_mul σ) using 1 <;> simp [slope] <;> ring
  have g := min.hasDerivAt_eq_zero ((dDeriv lv hv).sub e)
  have nz : (1+3*v^2)/2 ≠ 0 := by positivity
  exact (mul_right_cancel₀ nz (sub_eq_zero.mp g)).symm

theorem true_witness {ι : Type*} (P : ι→Probe) {e m H R : ℝ} (he : 0≤e) (hh : 0≤H)
    (dom : H≤edge m) (obs : ∀ i,H*|slope (P i) m| ≤ e) (risk : R<chord m H) :
    R<minimax P e := by
  obtain ⟨il,ir⟩ := (edge_iff hh).mpr dom
  have ok : closeFor P e (m-H) (m+H) := by
    intro i
    rw [exactSecant,abs_mul,abs_of_nonneg (by linarith : 0≤2*H)]
    have o := obs i
    unfold slope at o
    linarith
  have f := (minimax_iff P he).mpr (le_refl (minimax P e))
  obtain ⟨_,g⟩ := abs_le.mp ((menuPairs P _ _).mp f _ _ il ir ok)
  rw [←gap m H il ir] at risk
  linarith

end FiniteMenuPhase.ThreePointBridge
