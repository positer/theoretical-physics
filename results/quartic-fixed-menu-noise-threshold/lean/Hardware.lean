import Quartic
open SACQ SACQHardware
noncomputable section
namespace SACQHardware

/-- Uniform bound on the residual of the monic cubic/quartic direction
after removing an arbitrary lower-degree contribution. -/
def residualOK (s L : ℝ) := ∃ c d e : ℝ, ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
    |q c d e 1 s x| ≤ L

/-- EXACT continuum feasibility on every nonvertical hardware ray, not
a grid certificate and not an assumption that the best residual is attained. -/
theorem normRay (B s : ℝ) (hB : B ≠ 0) :
    (∃ c d e : ℝ, hw c d e B (B*s)) ↔ residualOK s (1/|B|) := by
  have hb : 0 < |B| := abs_pos.mpr hB
  constructor
  · rintro ⟨c,d,e,h⟩
    refine ⟨c/B,d/B,e/B,?_⟩
    intro x xl xu
    have scale : q (c/B) (d/B) (e/B) 1 s x * B = q c d e B (B*s) x := by
      unfold q; field_simp
    apply (le_div_iff₀ hb).mpr
    rw [←abs_mul,scale]; exact h x xl xu
  · rintro ⟨c,d,e,h⟩
    refine ⟨c*B,d*B,e*B,?_⟩
    intro x xl xu
    have scale : q (c*B) (d*B) (e*B) B (B*s) x = q c d e 1 s x * B := by
      unfold q; ring
    rw [scale,abs_mul]
    exact (le_div_iff₀ hb).mp (h x xl xu)

/-- At the half-range target level this excludes observers that merge either
physical pair, with the tolerance and readout measured on the actual priors. -/
theorem necessaryHalf (c d e B A ε r : ℝ) (he : 0≤ε) (hr : r<1/126)
    (h : ∃ f : ℝ→ℝ, ∀ s : Two, ok s → ∀ y : ℝ,
       |y-integral s (q c d e B A)|≤ε → |f y-holdout 2 s|≤r) :
    2*ε < |((21/20)*(B-9*A/20))/4| ∧
    2*ε < |((9/20)*(B+21*A/20))/4| := by
  have cond := (quarticRisk c d e B A ε r he).mp h
  constructor
  · by_contra! u
    have M := cond (-(3/4)) (3/10) (by norm_num [I]) (by norm_num [I]) (by
      convert u using 2; ring)
    rw [targetChords.1, abs_of_nonneg (by norm_num : (0:ℝ)≤1/63)] at M
    linarith
  · by_contra! u
    have M := cond (3/10) (3/4) (by norm_num [I]) (by norm_num [I]) (by
      convert u using 2; ring)
    rw [targetChords.2, abs_of_nonneg (by norm_num : (0:ℝ)≤1/63)] at M
    linarith

private theorem predRange (s : Two) (c d e B A : ℝ) (h : hw c d e B A) :
    |integral s (q c d e B A)|≤1 := by
  have mass := s.mass
  change 0 + s.w 0 + s.w 1 = 1 at mass
  change |0+s.w 0*q c d e B A (s.x 0)+s.w 1*q c d e B A (s.x 1)|≤1
  rw [zero_add] at *
  calc
    _ ≤ |s.w 0*q c d e B A (s.x 0)|+|s.w 1*q c d e B A (s.x 1)| := abs_add_le _ _
    _ ≤ s.w 0*1+s.w 1*1 := by
      rw [abs_mul,abs_mul,abs_of_nonneg (s.pos 0),abs_of_nonneg (s.pos 1)]
      exact add_le_add (mul_le_mul_of_nonneg_left (h _ (s.loc 0).1 (s.loc 0).2) (s.pos 0))
        (mul_le_mul_of_nonneg_left (h _ (s.loc 1).1 (s.loc 1).2) (s.pos 1))
    _ = 1 := by simpa using mass

/-- At noise >=1, all interval-bounded physical probes share the observation
zero. The full pair already forces radius 1/63; the constant estimator attains it.
This is a sufficient saturation threshold, not the sharp transition noise. -/
theorem saturated (ε r : ℝ) (he : 1≤ε) :
    (∃ c d e B A : ℝ, hw c d e B A ∧
      ∃ f : ℝ→ℝ, ∀ s : Two, ok s → ∀ y : ℝ,
       |y-integral s (q c d e B A)|≤ε → |f y-holdout 2 s|≤r) ↔ 1/63≤r := by
  have Tlo : I (-(3/4)) := by norm_num [I]
  have Thi : I (3/4) := by norm_num [I]
  constructor
  · rintro ⟨c,d,e,B,A,hw',f,hf⟩
    obtain ⟨l,hl,el⟩ := realize _ Tlo
    obtain ⟨u,hu,eu⟩ := realize _ Thi
    have lo := abs_le.mp (hf l hl 0 (by simpa using (predRange l c d e B A hw').trans he))
    have hi := abs_le.mp (hf u hu 0 (by simpa using (predRange u c d e B A hw').trans he))
    rw [(moments l hl).2.2.2,el] at lo
    rw [(moments u hu).2.2.2,eu] at hi
    norm_num [rfun] at lo hi
    linarith [lo.2,hi.1]
  · intro hr
    refine ⟨0,0,0,0,0,by intro x xl xu; norm_num [q],fun _ => rfun (3/10),?_⟩
    intro s hs y hy
    obtain ⟨⟨a,b⟩,_,_,g⟩ := moments s hs
    rw [g]
    have denom : 0<30-16*tr s := by linarith
    apply abs_le.mpr; constructor
    · unfold rfun; apply (le_trans (by linarith : -r ≤ -(1/63:ℝ)))
      field_simp; nlinarith
    · unfold rfun; apply le_trans _ hr
      field_simp; nlinarith

end SACQHardware
