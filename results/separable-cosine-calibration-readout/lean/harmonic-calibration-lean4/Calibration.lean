import Model
namespace BandCal
noncomputable section

/-- Equal gain is an additional piece of calibration information absent
from the main theorem. The absolute origins and phases are still independent. -/
def fixedAmb (A p q η : ℝ) : Prop := ∃ (c k : Cal) (z : Trace),
  c.gain=A ∧ k.gain=A ∧ Near p η c z ∧ Near q η k z

theorem fixed_threshold {A p q η : ℝ} (hA : 0 < A)
    (hq : 1/2 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) (hη : 0 ≤ η) :
    fixedAmb A p q η ↔ p-q ≤ η := by
  constructor
  · rintro ⟨c,k,z,hc,hk,hz,hz'⟩
    have hh := (tubes (signal p c) (signal q k) (mul_nonneg hη c.gain_pos.le)
      (mul_nonneg hη k.gain_pos.le)).1 ⟨z,hz,hz'⟩
    have h := (sorted_cost (hq.trans hqp) hq c k).trans
      (necessary_amp (by linarith) hp (by linarith) (hqp.trans hp) c k hh)
    rw [hc,hk,←mul_sub,←mul_sub,show 1-p-(1-q)=-(p-q) by ring,
      abs_mul,abs_mul,abs_neg,abs_of_nonneg hA.le,abs_of_nonneg (sub_nonneg.mpr hqp)] at h
    apply le_of_mul_le_mul_left (a:=A) _ hA
    linarith
  · intro h
    let c := canon A hA
    have hh : ∀ t, |signal p c t-signal q c t| ≤ η*A+η*A := by
      intro t
      have he : signal p c t-signal q c t = A*(p-q)*(Real.cos t.1-Real.cos t.2) := by
        simp [c,canon,signal,wx]; ring
      rw [he,abs_mul,abs_of_nonneg (mul_nonneg hA.le (sub_nonneg.mpr hqp))]
      have bd : |Real.cos t.1-Real.cos t.2| ≤ 2 := abs_le.mpr
        ⟨by linarith [Real.neg_one_le_cos t.1,Real.cos_le_one t.2],
         by linarith [Real.neg_one_le_cos t.2,Real.cos_le_one t.1]⟩
      nlinarith [mul_le_mul_of_nonneg_left bd (mul_nonneg hA.le (sub_nonneg.mpr hqp)),
        mul_le_mul_of_nonneg_left h hA.le]
    obtain ⟨z,h1,h2⟩ := (tubes (signal p c) (signal q c) (mul_nonneg hη hA.le)
      (mul_nonneg hη hA.le)).2 hh
    exact ⟨c,c,z,rfl,rfl,h1,h2⟩

/-- With *absolute* error ε>0 and no positive lower bound on gain, the
zero trace is feasible under both hypotheses, even with a common gain. -/
theorem absolute_floor {p q ε : ℝ} (hp : 0 ≤ p) (hP : p ≤ 1)
    (hq : 0 ≤ q) (hQ : q ≤ 1) (hε : 0 < ε) :
    ∃ c : Cal, (∀ t, |(0:ℝ) - signal p c t| ≤ ε) ∧
      (∀ t, |(0:ℝ)-signal q c t| ≤ ε) := by
  let c := canon ε hε
  refine ⟨c,?_,?_⟩ <;> intro t
  · simpa [c,canon] using (extrema hp hP c).1 t
  · simpa [c,canon] using (extrema hq hQ c).1 t
end
end BandCal
