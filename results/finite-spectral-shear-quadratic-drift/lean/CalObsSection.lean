import CalDiskCore
noncomputable section
namespace CalShear
open PhaseLC RawSection
/-- A known absolute gain only bounds the retained non-DC carrier; this
reference disk applies equally to dark channels and to both angular signs. -/
theorem ref_window (w : ℂ) (v η δ b : ℝ) (hv : ‖w‖≤v)
    (he : 0≤η) (hlt : η<v) (hd : 0≤δ)
    (hb : |b|≤min (Real.arcsin (η/v)) δ) :
 ‖w*(Real.cos (min (Real.arcsin (η/v)) δ):ℂ)-w*cis b‖≤η := by
 have vp := lt_of_le_of_lt he hlt
 let α:=Real.arcsin (η/v)
 let t:=min α δ
 have hα : 0≤α := Real.arcsin_nonneg.mpr (div_nonneg he vp.le)
 have ht : 0≤t := le_min hα hd
 have ha2 : α≤Real.pi/2 := Real.arcsin_le_pi_div_two _
 have hta : t≤α := min_le_left ..
 have hr := arc_disk t b ht (hta.trans ha2) hb
 have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos] : -(Real.pi/2)≤t) ha2 hta
 have sa : Real.sin α=η/v := Real.sin_arcsin (by linarith [div_nonneg he vp.le]) ((div_le_one vp).2 hlt.le)
 rw [←mul_sub,norm_mul]
 calc _ ≤ v*Real.sin α := mul_le_mul hv (hr.trans hs) (norm_nonneg _) vp.le
      _ = η := by rw [sa]; field_simp

theorem active_window (w : ℂ) (v η q e b : ℝ) (hv : ‖w‖≤v) (he : 0≤η)
    (hlt : η<v) (hb : |e-b|≤Real.arcsin (η/v)) :
 ‖w*cis (q+e)*(Real.cos (Real.arcsin (η/v)):ℂ)-w*cis (q+b)‖≤η := by
 have vp := lt_of_le_of_lt he hlt
 have hid : cis (q+e)*cis (b-e)=cis (q+b) := by rw [←cis_add]; congr 1; ring
 have hr := arc_disk (Real.arcsin (η/v)) (b-e) (Real.arcsin_nonneg.mpr (div_nonneg he vp.le))
      (Real.arcsin_le_pi_div_two _) (by rwa [abs_sub_comm])
 have sa : Real.sin (Real.arcsin (η/v))=η/v := Real.sin_arcsin (by linarith [div_nonneg he vp.le]) ((div_le_one vp).2 hlt.le)
 calc
  _ = ‖w*cis (q+e)‖*‖(Real.cos (Real.arcsin (η/v)):ℂ)-cis (b-e)‖ := by rw [←norm_mul,mul_sub,mul_assoc w (cis (q+e)) (cis (b-e)),hid]
  _ ≤ v*Real.sin (Real.arcsin (η/v)) := mul_le_mul (by simpa [norm_mul] using hv) hr (norm_nonneg _) vp.le
  _ = η := by rw [sa]; field_simp
end CalShear
