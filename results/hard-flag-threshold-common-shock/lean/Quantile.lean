import Power
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace ARM05.Cap
noncomputable section
open ARM05.Rect

private def quantile (γ u : ℝ) : ARM05.MarginInterval :=
  ⟨max 0 (min (1/2) (((2*u)^γ⁻¹)/2)),by
    constructor; exact le_max_left _ _
    exact max_le (by norm_num) (min_le_left _ _)⟩

private theorem qmeas {γ:ℝ} (hγ:0<γ) : Measurable (quantile γ) := by
  apply Measurable.subtype_mk
  exact measurable_const.max (measurable_const.min (((measurable_const.mul measurable_id).pow_const _).div_const _))

def powerLaw (γ:ℝ) : Measure ARM05.MarginInterval := cut.map (quantile γ)
instance {γ:ℝ} [Fact (0<γ)] : IsProbabilityMeasure (powerLaw γ) :=
  by unfold powerLaw; infer_instance

private theorem cut_above (x:ℝ) (hx:x∈Icc (0:ℝ) (1/2)) : cut.real (Ioi x)=1-2*x := by
  have he : Ioi x ∩ Ioo (0:ℝ) (1/2) = Ioo x (1/2) := by
    ext u; simp only [Set.mem_inter_iff,Set.mem_Ioi,Set.mem_Ioo]
    constructor
    · exact fun h => ⟨h.1,h.2.2⟩
    · exact fun h => ⟨h.1,hx.1.trans_lt h.1,h.2⟩
  unfold Measure.real cut
  rw [Measure.smul_apply,Measure.restrict_apply measurableSet_Ioi,he,Real.volume_Ioo]
  change ((2:ℝ≥0∞)*ENNReal.ofReal ((1:ℝ)/2-x)).toReal = _
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr hx.2)]; norm_num; ring

theorem power_tail {γ:ℝ} (hγ:0<γ) {x:ℝ} (hx:x∈Ioo (0:ℝ) (1/2)) :
    (powerLaw γ).real {z:ARM05.MarginInterval | x<(z:ℝ)}=1-(2*x)^γ := by
  have hp : 0<(2*x)^γ := Real.rpow_pos_of_pos (by linarith [hx.1]) _
  have h1 : (2*x)^γ < 1 := Real.rpow_lt_one (by linarith [hx.1]) (by linarith [hx.2]) hγ
  rw [powerLaw,map_measureReal_apply (qmeas hγ) (measurableSet_lt measurable_const measurable_subtype_coe)]
  have ae : ∀ᵐ u ∂cut, u∈Ioo (0:ℝ) (1/2) := by
    change (Ioo (0:ℝ) (1/2)) ∈ ae cut
    rw [mem_ae_iff]; change cut ((Ioo (0:ℝ) (1/2))ᶜ) = 0
    simp [cut,Measure.restrict_apply measurableSet_Ioo.compl]
  have he : (quantile γ ⁻¹' {z:ARM05.MarginInterval | x<(z:ℝ)}) =ᵐ[cut] Ioi ((2*x)^γ/2) := by
    filter_upwards [ae] with u hu
    change (x<max 0 (min (1/2) (((2*u)^γ⁻¹)/2))) ↔ (2*x)^γ/2<u
    have hu0 : 0≤2*u := by linarith [hu.1]
    have hqr := Real.lt_rpow_inv_iff_of_pos (by linarith [hx.1] : 0≤2*x) hu0 hγ
    rw [lt_max_iff,lt_min_iff]
    constructor
    · rintro (h|⟨_,h⟩)
      · linarith [hx.1]
      · have hn := hqr.mp (by linarith); linarith
    · intro h; exact Or.inr ⟨hx.2,by have hh := hqr.mpr (by linarith); linarith⟩
  rw [measureReal_congr he,cut_above _ ⟨by linarith,by linarith⟩]; ring

theorem actual_power_calibration {γ:ℝ} (hγ:0<γ) : Calibration (powerLaw γ) (powerH γ) :=
  calibrated_power _ hγ (fun _ hx => power_tail hγ hx)

#print axioms power_tail
#print axioms actual_power_calibration
end
end ARM05.Cap
