import PhaseLC
noncomputable section
namespace RawSection
open PhaseLC
/-- Sharp common center of the unit phasor arc. Holds on the closed disk. -/
theorem arc_disk (α t : ℝ) (ha : 0≤α) (hb : α≤Real.pi/2) (ht : |t|≤α) :
    ‖(Real.cos α : ℂ) - cis t‖ ≤ Real.sin α := by
  have hπ := Real.pi_pos
  have hc := Real.cos_nonneg_of_mem_Icc (show α ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith,hb⟩)
  have hs := Real.sin_nonneg_of_mem_Icc (show α ∈ Set.Icc 0 Real.pi from ⟨ha,by linarith⟩)
  have cct := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) (show α≤Real.pi by linarith) ht
  rw [Real.cos_abs] at cct
  have hsq : ‖(Real.cos α : ℂ)-cis t‖^2 =
      (Real.cos α-Real.cos t)^2 + (Real.sin t)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,cis_euler]
    simp only [Complex.sub_re, Complex.sub_im,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]; ring
  nlinarith only [hs, norm_nonneg ((Real.cos α : ℂ)-cis t), hsq,
    mul_nonneg hc (sub_nonneg.mpr cct), Real.sin_sq_add_cos_sq α, Real.sin_sq_add_cos_sq t]

/-- All high and low coordinate errors are controlled by the same arc bound,
including unit carrier, assessed against the exact radius η, not 2η. -/
theorem scaled_disk (v η t : ℝ) (he : 0≤η) (hlt : η<v)
    (ht : |t|≤Real.arcsin (η/v)) (c : ℂ) (hc : ‖c‖=1) :
    ‖(v:ℂ)*c*(Real.cos (Real.arcsin (η/v)):ℂ) - (v:ℂ)*c*cis t‖ ≤ η := by
  have hv : 0<v := lt_of_le_of_lt he hlt
  have hq : 0≤η/v := div_nonneg he hv.le
  have h1 : η/v≤1 := (div_le_one hv).2 hlt.le
  have h := arc_disk (Real.arcsin (η/v)) t (Real.arcsin_nonneg.mpr hq) (Real.arcsin_le_pi_div_two _) ht
  rw [← mul_sub,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv,hc,mul_one]
  rw [Real.sin_arcsin (by linarith) h1] at h
  calc
    _ ≤ v*(η/v) := mul_le_mul_of_nonneg_left h hv.le
    _ = η := by field_simp

/-- A carrier shared across the high and reference coefficients. The
per-world absolute gain has unknown phase e/2, but their relative gain is 1. -/
theorem common_pair (v η q e : ℝ) (he : 0≤η) (hlt : η<v)
    (herr : |e|≤2*Real.arcsin (η/v)) (c : ℂ) (hc : ‖c‖=1) :
    let α := Real.arcsin (η/v)
    let z := cis (q+e)
    ‖(v:ℂ)*c*(Real.cos α:ℂ) - (v:ℂ)*c*cis (e/2)‖ ≤ η ∧
    ‖(v:ℂ)*c*z*(Real.cos α:ℂ) - (v:ℂ)*c*cis q*cis (e/2)‖ ≤ η := by
  dsimp only
  have ht : |e/2|≤Real.arcsin (η/v) := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  refine ⟨scaled_disk v η (e/2) he hlt ht c hc,?_⟩
  have hn : |-(e/2)|≤Real.arcsin (η/v) := by rwa [abs_neg]
  have h := scaled_disk v η (-(e/2)) he hlt hn (c*cis (q+e)) (by simp [hc])
  have id : cis (q+e)*cis (-(e/2)) = cis q * cis (e/2) := by rw [← cis_add,← cis_add]; congr 1; ring
  convert h using 1 <;> simp only [mul_assoc, id]
end RawSection
