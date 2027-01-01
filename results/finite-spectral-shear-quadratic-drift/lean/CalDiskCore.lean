import RawDisk
noncomputable section
namespace CalShear
open PhaseLC RawSection
open scoped BigOperators

/-- Deterministic residual splitting in the partial-calibration interval.
This includes both endpoints and exact zero noise. -/
theorem split_budget (α δ e : ℝ) (ha : 0≤α) (hd : 0≤δ)
  (he : |e|≤α+min α δ) :
  ∃ b : ℝ, |b|≤min α δ ∧ |e-b|≤α := by
  let t := min α δ
  have ht : 0≤t := le_min ha hd
  by_cases hp : 0≤e
  · refine ⟨min e t,?_,?_⟩
    · rw [abs_of_nonneg (le_min hp ht)]; exact min_le_right .. 
    · rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left ..))]
      rcases le_total e t with h|h
      · rw [min_eq_left h,sub_self]; exact ha
      · rw [min_eq_right h]; linarith only [le_trans (le_abs_self e) he]
  · refine ⟨-(min (-e) t),?_,?_⟩
    · rw [abs_neg,abs_of_nonneg (le_min (by linarith) ht)]; exact min_le_right ..
    · rw [sub_neg_eq_add,abs_of_nonpos (by linarith only [min_le_left (-e) t])]
      rcases le_total (-e) t with h|h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; rw [abs_of_nonpos (by linarith)] at he; linarith

/-- The baseline and active sample attain the closed radius under a shared
partially known phase. Physical realization of all such b is a separate
statement; the lemma does not assume it. -/
theorem band_disks (v η δ q e : ℝ) (he : 0≤η) (hlt : η<v) (hd : 0≤δ)
  (h : |e|≤Real.arcsin (η/v)+min (Real.arcsin (η/v)) δ) :
  ∃ b : ℝ, |b|≤min (Real.arcsin (η/v)) δ ∧
    ‖(v:ℂ)*(Real.cos (min (Real.arcsin (η/v)) δ):ℂ) - (v:ℂ)*cis b‖≤η ∧
    ‖(v:ℂ)*cis (q+e)*(Real.cos (Real.arcsin (η/v)):ℂ) -
      (v:ℂ)*cis q*cis b‖≤η := by
  have hp := lt_of_le_of_lt he hlt
  let α := Real.arcsin (η/v)
  let t := min α δ
  have hα : 0≤α := Real.arcsin_nonneg.mpr (div_nonneg he hp.le)
  obtain ⟨b,hb,heb⟩ := split_budget α δ e hα hd h
  refine ⟨b,hb,?_,?_⟩
  · have ht : 0≤t := le_min hα hd
    have hta : t≤α := min_le_left ..
    have ha2 : α≤Real.pi/2 := Real.arcsin_le_pi_div_two _
    have hoff := arc_disk t b ht (hta.trans ha2) hb
    have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos] : -(Real.pi/2)≤t) ha2 hta
    have sa : Real.sin α=η/v := Real.sin_arcsin (by linarith [div_nonneg he hp.le]) ((div_le_one hp).2 hlt.le)
    rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    calc _ ≤ v*Real.sin α := mul_le_mul_of_nonneg_left (hoff.trans hs) hp.le
         _ = η := by rw [sa]; field_simp
  · have heq : cis (q+e)*cis (b-e)=cis q*cis b := by rw [←cis_add,←cis_add]; congr 1; ring
    have w := scaled_disk v η (b-e) he hlt (by rwa [abs_sub_comm]) (cis (q+e)) (cis_norm _)
    simpa only [mul_assoc,heq] using w

end CalShear
