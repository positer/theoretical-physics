import Core
namespace BandCal
noncomputable section

theorem wx_mem {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ 1) (s : Bool) : 0 ≤ wx p s ∧ wx p s ≤ 1 := by
  cases s <;> simp [wx] <;> constructor <;> linarith

/-- The positive scale really is the half-width of the full model. -/
theorem extrema {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ 1) (c : Cal) :
    (∀ t, |signal p c t - c.base| ≤ c.gain) ∧
    (∃ t, signal p c t = c.base + c.gain) ∧
    ∃ t, signal p c t = c.base - c.gain := by
  obtain ⟨hl,hu⟩ := wx_mem hp hP c.swap
  constructor
  · intro t
    dsimp [signal]
    have h1 : |c.gain * wx p c.swap * Real.cos (t.1-c.ox)| ≤ c.gain*wx p c.swap := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg c.gain_pos.le hl)]
      nlinarith [mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ : |Real.cos (t.1-c.ox)| ≤ 1) (mul_nonneg c.gain_pos.le hl)]
    have h2 : |c.gain * (1-wx p c.swap) * Real.cos (t.2-c.oy)| ≤ c.gain*(1-wx p c.swap) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg c.gain_pos.le (sub_nonneg.mpr hu))]
      nlinarith [mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ : |Real.cos (t.2-c.oy)| ≤ 1) (mul_nonneg c.gain_pos.le (sub_nonneg.mpr hu))]
    rw [show c.base + c.gain * wx p c.swap * Real.cos (t.1 - c.ox) +
          c.gain * (1 - wx p c.swap) * Real.cos (t.2-c.oy) - c.base =
          c.gain * wx p c.swap * Real.cos (t.1 - c.ox) +
          c.gain * (1 - wx p c.swap) * Real.cos (t.2-c.oy) by ring]
    linarith [abs_add_le (c.gain * wx p c.swap * Real.cos (t.1-c.ox))
      (c.gain*(1-wx p c.swap)*Real.cos (t.2-c.oy))]
  · constructor
    · exact ⟨(c.ox,c.oy), by simp [signal]; ring⟩
    · exact ⟨(c.ox+Real.pi,c.oy+Real.pi), by simp [signal]; ring⟩

/-- Pointwise proximity of two signals implies this amplitude inequality,
despite arbitrary offsets and independent axis phases on both signals. -/
theorem necessary_amp {p q d : ℝ} (hp : 0 ≤ p) (hP : p ≤ 1) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (c k : Cal) (H : ∀ t, |signal p c t - signal q k t| ≤ d) :
    |c.gain*wx p c.swap-k.gain*wx q k.swap| +
    |c.gain*(1-wx p c.swap)-k.gain*(1-wx q k.swap)| ≤ d := by
  obtain ⟨p0,p1⟩ := wx_mem hp hP c.swap
  obtain ⟨q0,q1⟩ := wx_mem hq hQ k.swap
  obtain ⟨x,hx⟩ := one_angle (mul_nonneg c.gain_pos.le p0) (mul_nonneg k.gain_pos.le q0) c.ox k.ox
  obtain ⟨y,hy⟩ := one_angle (mul_nonneg c.gain_pos.le (sub_nonneg.mpr p1))
    (mul_nonneg k.gain_pos.le (sub_nonneg.mpr q1)) c.oy k.oy
  have hi := (abs_le.mp (H (x,y))).2
  have lo := (abs_le.mp (H (x+Real.pi,y+Real.pi))).1
  dsimp [signal] at hi lo
  simp only [show ∀ a b : ℝ, a+Real.pi-b=(a-b)+Real.pi by intro x y; ring,
    Real.cos_add_pi, mul_neg] at lo
  linarith

theorem sorted_cost {p q : ℝ} (hp : 1/2 ≤ p) (hq : 1/2 ≤ q) (c k : Cal) :
    |c.gain*p-k.gain*q| + |c.gain*(1-p)-k.gain*(1-q)| ≤
    |c.gain*wx p c.swap-k.gain*wx q k.swap| +
    |c.gain*(1-wx p c.swap)-k.gain*(1-wx q k.swap)| := by
  have hh := pair_sort (a:=c.gain*p) (b:=c.gain*(1-p)) (c:=k.gain*q) (d:=k.gain*(1-q))
    (mul_le_mul_of_nonneg_left (by linarith) c.gain_pos.le)
    (mul_le_mul_of_nonneg_left (by linarith) k.gain_pos.le)
  cases c.swap <;> cases k.swap <;> simp [wx] <;> linarith

/-- Necessity uses compatible observed traces, not noiseless band-shape
vectors. All competing calibrations are allowed. -/
theorem necessary {p q η : ℝ} (hp : 1/2 ≤ p) (hP : p ≤ 1) (hq : 1/2 ≤ q) (hQ : q ≤ 1)
    (hη : 0 ≤ η) (H : Ambiguous p q η) : thres p q ≤ η := by
  obtain ⟨z, ⟨c,hc⟩, ⟨k,hk⟩⟩ := H
  have h := (tubes (signal p c) (signal q k) (mul_nonneg hη c.gain_pos.le)
    (mul_nonneg hη k.gain_pos.le)).1 ⟨z,hc,hk⟩
  have hAmp := necessary_amp (by linarith : 0 ≤ p) hP (by linarith : 0 ≤ q) hQ c k h
  have hs := (sorted_cost hp hq c k).trans hAmp
  have hL := sum_bound (A:=c.gain) (B:=k.gain) (by linarith : 1 ≤ p+q) hP hQ
  have hm := mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ p+q)
  dsimp [thres]
  apply (div_le_iff₀ (by linarith : 0 < p+q)).2
  apply le_of_mul_le_mul_right (a:=c.gain+k.gain) _ (by linarith [c.gain_pos,k.gain_pos])
  nlinarith

def canon (A : ℝ) (hA : 0 < A) : Cal :=
  ⟨A,hA,0,0,0,false⟩

theorem sufficient {p q η : ℝ} (hq : 1/2 ≤ q) (hqp : q ≤ p)
    (hη : 0 ≤ η) (H : thres p q ≤ η) : Ambiguous p q η := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  let c := canon q hq0
  let k := canon p hp0
  have ht := (div_le_iff₀ (by linarith : 0 < p+q)).1 H
  have sig : ∀ t, |signal p c t-signal q k t| ≤ η*c.gain+η*k.gain := by
    intro t
    have e : signal p c t-signal q k t=(q-p)*Real.cos t.2 := by
      simp [signal,c,k,canon,wx]; ring
    rw [e,abs_mul,abs_of_nonpos (by linarith : q-p ≤ 0)]
    change _ ≤ η*q+η*p
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩ :
      |Real.cos t.2| ≤ 1) (sub_nonneg.mpr hqp)]
  obtain ⟨z,h1,h2⟩ := (tubes (signal p c) (signal q k)
    (mul_nonneg hη c.gain_pos.le) (mul_nonneg hη k.gain_pos.le)).2 sig
  exact ⟨z,⟨c,h1⟩,⟨k,h2⟩⟩

theorem exact {p q η : ℝ} (hq : 1/2 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) (hη : 0 ≤ η) :
    Ambiguous p q η ↔ thres p q ≤ η :=
  ⟨necessary (hq.trans hqp) hp hq (hqp.trans hp) hη, sufficient hq hqp hη⟩

theorem decoder_iff {p q η : ℝ} :
    (∃ D : Trace → Bool, (∀ y, Compatible p η y → D y = true) ∧
      (∀ y, Compatible q η y → D y = false)) ↔ ¬ Ambiguous p q η := by
  classical
  constructor
  · rintro ⟨D,h1,h2⟩ ⟨z,hp,hq⟩
    simpa [h1 z hp] using h2 z hq
  · intro h
    refine ⟨fun z => decide (Compatible p η z), ?_, ?_⟩
    · intro z h; simp [h]
    · intro z hz; have hn : ¬ Compatible p η z := fun hp => h ⟨z,hp,hz⟩
      simp [hn]

theorem exact_decoder {p q η : ℝ} (hq : 1/2 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) (hη : 0 ≤ η) :
    (∃ D : Trace → Bool, (∀ y, Compatible p η y → D y = true) ∧
      (∀ y, Compatible q η y → D y = false)) ↔ η < thres p q := by
  rw [decoder_iff, exact hq hqp hp hη, not_le]

end
end BandCal
