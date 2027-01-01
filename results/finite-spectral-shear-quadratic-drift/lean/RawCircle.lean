import SwitchPhysical
noncomputable section
namespace RawSection
open SwitchLC QuadLC PhaseLC RetainedLC SignedLC ClockLC PulseLC

/-- Canonical compact metric representative. Boundary ±π/2 may both be
represented; for positivity only the closed bound is needed. -/
theorem circle_rep (x : ℝ) : ∃ k : ℤ, |x+(k:ℝ)*Real.pi|≤Real.pi/2 := by
  obtain ⟨k,h⟩ := principal_lift (2*x)
  refine ⟨k,?_⟩
  have hz : x+(k:ℝ)*Real.pi=pr (2*x)/2 := by linarith only [h]
  rw [hz,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) (by norm_num)

/-- For every ±1 schedule a shift of metric representative by kπ is exactly
absorbed by a *single linear longitudinal term* in the shared quadratic drift. -/
theorem rep_phasor (u : ℕ→ℤ) (su : ∀ j, u j=1 ∨ u j= -1)
    (a b d x e : ℝ) (k : ℤ) (j : ℕ) :
    cis (pol a (b+k*Real.pi) d j-enc u (x+k*Real.pi) j+e) =
      cis (pol a b d j-enc u x j+e) := by
  apply (cis_same _ _).2
  apply (period_cis _).2
  rcases su j with hj|hj
  · refine ⟨0,?_⟩; simp only [pol,enc,hj]; push_cast; ring
  · refine ⟨(j:ℤ)*k,?_⟩; simp only [pol,enc,hj]; push_cast; ring

theorem circle_shift_near (z x r : ℝ) (k : ℤ) :
    Near z (x+k*Real.pi) r ↔ Near z x r := by
  constructor
  · rintro ⟨t,ht⟩; refine ⟨t+k,?_⟩
    convert ht using 2; push_cast; ring
  · rintro ⟨t,ht⟩; refine ⟨t-k,?_⟩
    convert ht using 2; push_cast; ring

/-- With an unwrapped x' in the principal compact interval there is one
strictly positive metric lower bound for every witness. -/
theorem star_metric {a T b x : ℝ} (hT : 0<T) (hb : 0<b)
    (ha : Real.pi/(4*T*b)<a) (hx : |x|≤Real.pi/2) :
    |x/(2*T*b)|<a ∧ 0<a*a-(x/(2*T*b))^2 := by
  have hden : 0<2*T*b := by positivity
  have hhalf : (Real.pi/2)/(2*T*b)=Real.pi/(4*T*b) := by field_simp; ring
  have h : |x/(2*T*b)|<a := by
    rw [abs_div,abs_of_pos hden]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hx hden.le) (hhalf ▸ ha)
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  exact ⟨h,by nlinarith only [mul_pos (sub_pos.mpr hu) (show 0<a+x/(2*T*b) by linarith only [hl])]⟩
end RawSection
