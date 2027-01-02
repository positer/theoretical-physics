import TrueSupport
namespace QStrip.RealSupport
noncomputable section
def dP (v : ℝ) := 112*v^6+240*v^4-432*v^3+144*v^2-336*v+277
theorem crit_deriv (v : ℝ) : HasDerivAt Pcrit (dP v) v := by
  have g := hasDerivAt_id v
  have h := ((((((((g.pow 7).const_mul 16).add ((g.pow 5).const_mul 48)).sub ((g.pow 4).const_mul 108)).add ((g.pow 3).const_mul 48)).sub ((g.pow 2).const_mul 168)).add (g.const_mul 277)).sub_const 60)
  unfold Pcrit dP
  convert h using 1 <;> simp <;> ring

theorem crit_deriv_margin {v : ℝ} (h0 : 0≤v) (hv : v≤26/100) : 180<dP v := by
  have e := pow_le_pow_left₀ h0 hv 3
  norm_num at e
  unfold dP; linarith only [e,hv, sq_nonneg v, pow_nonneg h0 6,pow_nonneg h0 4]

theorem crit_increasing : StrictMonoOn Pcrit (Set.Icc 0 (26/100)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..)
  · unfold Pcrit; fun_prop
  · intro v hv; have H := interior_subset hv
    rw [(crit_deriv v).deriv]
    linarith only [crit_deriv_margin H.1 H.2]

theorem critical_root : ∃! v : ℝ, v∈Set.Icc 0 (26/100) ∧ Pcrit v=0 := by
  have C : Continuous Pcrit := by unfold Pcrit; fun_prop
  obtain ⟨v,hv,ev⟩ := intermediate_value_Icc (by norm_num : (2544/10000:ℝ)≤2546/10000) C.continuousOn
    (show 0∈Set.Icc (Pcrit (2544/10000)) (Pcrit (2546/10000)) by norm_num [Pcrit])
  have vv : v ∈ Set.Icc 0 (26/100) := ⟨by linarith [hv.1],by linarith [hv.2]⟩
  refine ⟨v,⟨vv,ev⟩,?_⟩; intro y hy
  exact crit_increasing.injOn hy.1 vv (hy.2.trans ev.symm)

theorem critical_bracket {v : ℝ} (hv : v∈Set.Icc 0 (26/100)) (h : Pcrit v=0) :
    25447121123985764803/10^20 < v ∧ v < 25447121123985764804/10^20 := by
  have h1 : Pcrit (25447121123985764803/10^20) < 0 := by norm_num [Pcrit]
  have h2 : 0 < Pcrit (25447121123985764804/10^20) := by norm_num [Pcrit]
  have u1 : (25447121123985764803/10^20:ℝ)∈Set.Icc 0 (26/100) := by norm_num
  have u2 : (25447121123985764804/10^20:ℝ)∈Set.Icc 0 (26/100) := by norm_num
  constructor
  · by_contra! no; have t := crit_increasing.monotoneOn hv u1 no; linarith only [t,h,h1]
  · by_contra! no; have t := crit_increasing.monotoneOn u2 hv no; linarith only [t,h,h2]
end
end QStrip.RealSupport
