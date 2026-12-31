import Double

noncomputable section
open SACQ SACQHardware
namespace SACQTwoRead

theorem denPos {ε m h : ℝ} (a : allowed ε m h) :
    0 < 16*((15/8-m)^2-h^2) := by
  have dx : 0<15/8-(m-h) := by linarith [a.2.1.2]
  have dz : 0<15/8-(m+h) := by linarith [a.2.2.1.2]
  nlinarith only [mul_pos dx dz]

/-- This estimate uses both readouts, not just the range of a relaxed surrogate. -/
theorem lowUpper {ε m h : ℝ} (he : 0≤ε) (ee : ε≤1/2) (a : allowed ε m h) :
    chord m h ≤ 4*ε/(169-64*ε^2) := by
  have d := denPos a
  obtain ⟨h0,_,hr,hh,h4⟩ := a
  have mhi : m≤3/4 := by linarith [hr.2]
  have de : 0 < 169-64*ε^2 := by nlinarith [mul_nonneg he (show 0≤1/2-ε by linarith)]
  have HS : ε*h^2 ≤ h*ε^2 := by
    have u := mul_nonneg (mul_nonneg h0 he) (sub_nonneg.mpr hh)
    nlinarith only [u]
  have B : h*(169/64) ≤ ε*(15/8-m)^2 := by
    by_cases hm : m≤1/4
    · have k : 169/64 ≤ (15/8-m)^2 := by
        nlinarith only [mul_nonneg (show 0≤1/4-m by linarith) (show 0≤7/2-m by linarith)]
      exact (mul_le_mul_of_nonneg_left k h0).trans (mul_le_mul_of_nonneg_right hh (sq_nonneg _))
    · have hm' : 0≤m-1/4 := by linarith
      have pp : 0≤4*m^2-14*m+169/16 := by nlinarith only [sq_nonneg m,mhi]
      have k : 169/64 ≤ 4*m*(15/8-m)^2 := by nlinarith only [mul_nonneg hm' pp]
      have k1 := mul_le_mul_of_nonneg_left k h0
      have k2 := mul_le_mul_of_nonneg_right (abs_le.mp h4).2 (sq_nonneg (15/8-m))
      nlinarith only [k1,k2]
  unfold chord
  apply (div_le_div_iff₀ d de).mpr
  nlinarith only [B,HS]

/-- The endpoint and the linear readout alone give this bound. -/
theorem tailUpper {ε m h x : ℝ} (a : allowed ε m h) (hh : h≤x) :
    chord m h ≤ 4*x/(81+144*x) := by
  have d := denPos a
  have h0 := a.1
  have mhi := a.2.2.1.2
  have x0 : 0≤x := h0.trans hh
  have dx : 0<81+144*x := by linarith
  have k0 : 0≤3/4-h-m := by linarith
  have k1 : 0≤3-m+h := by linarith
  have k2 := mul_nonneg k0 k1
  have k3 : (9/8+h)^2 ≤ (15/8-m)^2 := by nlinarith only [k2]
  have k4 := mul_le_mul_of_nonneg_left k3 x0
  unfold chord
  apply (div_le_div_iff₀ d dx).mpr
  nlinarith only [k4,hh]

theorem lowWitness {ε : ℝ} (he : 0≤ε) (hh : ε≤1/2) :
    allowed ε (1/4) ε ∧ chord (1/4) ε = 4*ε/(169-64*ε^2) := by
  constructor
  · refine ⟨he,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,le_rfl,?_⟩
    rw [show 4*(1/4:ℝ)*ε=ε by ring,abs_of_nonneg he]
  · unfold chord
    have eq : 169-64*ε^2=4*(16*((15/8-(1/4:ℝ))^2-ε^2)) := by ring
    rw [eq]; field_simp

theorem middleWitness {ε : ℝ} (hl : 1/2≤ε) (hr : ε≤3/4) :
    allowed ε (3/4-ε) ε ∧ chord (3/4-ε) ε = 4*ε/(81+144*ε) := by
  have he : 0≤ε := by linarith
  constructor
  · refine ⟨he,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,le_rfl,?_⟩
    apply abs_le.mpr
    constructor
    · nlinarith only [he,mul_nonneg (sub_nonneg.mpr hr) he]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hl) he]
  · unfold chord
    have eq : 81+144*ε=4*(16*((15/8-(3/4-ε))^2-ε^2)) := by ring
    rw [eq]; field_simp

theorem saturatedWitness {ε : ℝ} (he : 3/4≤ε) :
    allowed ε 0 (3/4) ∧ chord 0 (3/4)=1/63 := by
  constructor
  · refine ⟨by norm_num,⟨by norm_num,by norm_num⟩,⟨by norm_num,by norm_num⟩,he,?_⟩
    simp only [mul_zero, zero_mul, abs_zero]; linarith
  · norm_num [chord]

theorem exactLow {ε r : ℝ} (he : 0≤ε) (hh : ε≤1/2) :
    feasible ε r ↔ 4*ε/(169-64*ε^2)≤r := by
  rw [radiusChords]
  obtain ⟨wa,wr⟩ := lowWitness he hh
  constructor
  · intro p; rw [←wr]; exact p _ _ wa
  · intro h m t a; exact (lowUpper he hh a).trans h

theorem exactMiddle {ε r : ℝ} (hl : 1/2≤ε) (hr : ε≤3/4) :
    feasible ε r ↔ 4*ε/(81+144*ε)≤r := by
  rw [radiusChords]
  obtain ⟨wa,wr⟩ := middleWitness hl hr
  constructor
  · intro p; rw [←wr]; exact p _ _ wa
  · intro h m t a; exact (tailUpper a a.2.2.2.1).trans h

theorem exactSaturated {ε r : ℝ} (he : 3/4≤ε) :
    feasible ε r ↔ 1/63≤r := by
  rw [radiusChords]
  obtain ⟨wa,wr⟩ := saturatedWitness he
  constructor
  · intro p; rw [←wr]; exact p _ _ wa
  · intro h m t a
    have tmax : t≤3/4 := by linarith [a.2.1.1,a.2.2.1.2]
    have tail := tailUpper a tmax
    norm_num at tail
    exact tail.trans h

def R34 (ε : ℝ) := if ε≤1/2 then 4*ε/(169-64*ε^2) else
  if ε≤3/4 then 4*ε/(81+144*ε) else 1/63

theorem R34Exact (ε r : ℝ) (he : 0≤ε) : feasible ε r ↔ R34 ε ≤ r := by
  unfold R34
  split_ifs with h j
  · exact exactLow he h
  · exact exactMiddle (by linarith) j
  · exact exactSaturated (by linarith)

#print axioms denPos
#print axioms lowUpper
#print axioms tailUpper
#print axioms lowWitness
#print axioms middleWitness
#print axioms saturatedWitness
#print axioms exactLow
#print axioms exactMiddle
#print axioms exactSaturated
#print axioms R34Exact
end SACQTwoRead
