import MenuCount
import Quartic
open SACQ SACQHardware
namespace QStrip
noncomputable section

/-- Exact positive chord half-width at which the two-atom Stieltjes target
changes by 2r, expressed in its rationalized, nonsingular form. -/
def levelwidth (r t : ℝ) :=
  (32*r)*(15/8-t)^2/(1+Real.sqrt (1+(32*r)^2*(15/8-t)^2))
def gate (ε r t : ℝ) := ε / levelwidth r t

theorem levelwidth_spec {r t : ℝ} (hr : 0<r) (ht : t<15/8) :
    0<levelwidth r t ∧ 16*r*((15/8-t)^2-(levelwidth r t)^2) = levelwidth r t := by
  let z : ℝ := 15/8-t
  let k : ℝ := 32*r
  let s := Real.sqrt (1+k^2*z^2)
  have hs : s^2=1+k^2*z^2 := Real.sq_sqrt (by positivity)
  have hs0 : 0≤s := Real.sqrt_nonneg _
  have hd : 0<1+s := by linarith
  have hz : 0<z := by dsimp [z]; linarith
  have hk : 0<k := by dsimp [k]; positivity
  change 0 < k*z^2/(1+s) ∧ 16*r*(z^2-(k*z^2/(1+s))^2)=k*z^2/(1+s)
  constructor
  · positivity
  · rw [show 16*r=k/2 by dsimp [k]; ring]
    field_simp [hd.ne']
    nlinarith only [hs]

/-- Literal arbitrary-decoder definition, quantifying over the unchanged public
two-atom prior, physical moments and Stieltjes holdout (SACQHardware). -/
def feasible {n : ℕ} (P : Fin n → Probe) (ε r : ℝ) : Prop :=
  ∃ f : (Fin n → ℝ) → ℝ, ∀ (s : Two), ok s → ∀ y : Fin n → ℝ,
    (∀ i, |y i - integral s ((P i).eval)| ≤ ε) → |f y-holdout 2 s|≤r

theorem raw_mean (p : Probe) (s : Two) (hs : ok s) :
    integral s p.eval=p.mean (tr s) := by
  rw [show p.eval=q p.c p.d p.e p.b p.a by rfl,
    quarticResponse s hs]
  unfold g Probe.mean; ring

theorem genuine_menu_chord {n : ℕ} {P : Fin n→Probe} {ε r t d : ℝ}
    (hf : feasible P ε r) (hd : 0≤d) (hleft : I (t-d)) (hright : I (t+d))
    (hread : ∀i, d*|(P i).resp t|≤ε) :
    rfun (t+d)-rfun (t-d)≤2*r := by
  obtain ⟨f,hf⟩ := hf
  obtain ⟨s,hs,es⟩ := realize (t-d) hleft
  obtain ⟨w,hw,ew⟩ := realize (t+d) hright
  let y (i : Fin n) := ((P i).mean (t+d)+(P i).mean (t-d))/2
  have cs (i : Fin n) : |y i-integral s (P i).eval|≤ε := by
    rw [raw_mean _ _ hs, es]
    rw [show y i-(P i).mean (t-d)=d*(P i).resp t by dsimp [y]; linarith [(physical_chord (P i) t d)]]
    rw [abs_mul,abs_of_nonneg hd]; exact hread i
  have cw (i : Fin n) : |y i-integral w (P i).eval|≤ε := by
    rw [raw_mean _ _ hw, ew]
    rw [show y i-(P i).mean (t+d)= -(d*(P i).resp t) by dsimp [y]; linarith [(physical_chord (P i) t d)]]
    rw [abs_neg,abs_mul,abs_of_nonneg hd]; exact hread i
  have fs := abs_le.mp (hf s hs y cs)
  have fw := abs_le.mp (hf w hw y cw)
  rw [(moments _ hs).2.2.2,es] at fs
  rw [(moments _ hw).2.2.2,ew] at fw
  linarith [fs.2,fw.1]

private theorem finite_width {n : ℕ} (a : Fin n → ℝ) {ε h : ℝ} (he : 0<ε)
    (an : ∀i, 0≤a i) (small : ∀i, h*a i<ε) (s : Finset (Fin n)) :
    ∃ d, h<d ∧ ∀i∈s, d*a i ≤ ε := by
  induction s using Finset.induction_on with
  | empty => exact ⟨h+1,by linarith,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨d,hd,had⟩ := ih
    have ei : ∃ e, h<e ∧ e*a i≤ε := by
      by_cases z : a i=0
      · exact ⟨h+1,by linarith,by simp [z,he.le]⟩
      · have ai := (an i).lt_of_ne' z
        exact ⟨ε/a i,(lt_div_iff₀ ai).2 (small i),by rw [div_mul_cancel₀ _ z]⟩
    obtain ⟨e,he',hei⟩ := ei
    refine ⟨min d e,lt_min hd he',?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (mul_le_mul_of_nonneg_right (min_le_right d e) (an _)).trans hei
    · exact (mul_le_mul_of_nonneg_right (min_le_left d e) (an _)).trans (had j hj)

theorem true_gate_coverage {n : ℕ} (P : Fin n → Probe) {ε r t : ℝ} (he : 0<ε) (hr : 0<r)
    (hf : feasible P ε r) (ht : t<15/8)
    (hlo : levelwidth r t < t+3/4) (hhi : levelwidth r t < 3/4-t) :
    ∃ i, gate ε r t ≤ |(P i).resp t| := by
  obtain ⟨hw,hwid⟩ := levelwidth_spec hr ht
  by_contra! hbad
  have hsmall (i : Fin n) : levelwidth r t * |(P i).resp t| < ε := by
    have hh := (lt_div_iff₀ hw).1 (hbad i); linarith
  obtain ⟨e,hle,hp⟩ := finite_width (fun i => |(P i).resp t|) he (fun i => abs_nonneg _) hsmall Finset.univ
  let d := min e (min (3/4-t) (t+3/4))
  have hdw : levelwidth r t < d := lt_min hle (lt_min hhi hlo)
  have hdp := hw.trans hdw
  have hd1 : d ≤ 3/4-t := (min_le_right _ _).trans (min_le_left _ _)
  have hd2 : d ≤ t+3/4 := (min_le_right _ _).trans (min_le_right _ _)
  have il : I (t-d) := ⟨by linarith,by linarith⟩
  have ir : I (t+d) := ⟨by linarith,by linarith⟩
  have bounded := genuine_menu_chord hf hdp.le il ir (fun i =>
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans (hp i (Finset.mem_univ i)))
  have zpos : 0 < 15/8-t := by linarith
  have den1 : 0 < 15/8-(t+d) := by linarith
  have den2 : 0 < 15/8-(t-d) := by linarith
  have d1 : 30-16*(t+d)≠0 := by linarith
  have d2 : 30-16*(t-d)≠0 := by linarith
  have dent : 0 < (15/8-t)^2-d^2 := by nlinarith [mul_pos den1 den2]
  have gap : rfun (t+d)-rfun (t-d)=d/(8*((15/8-t)^2-d^2)) := by
    apply (eq_div_iff (by positivity : 8*((15/8-t)^2-d^2) ≠ 0)).2; unfold rfun; field_simp [d1,d2]; ring
  rw [gap] at bounded
  have bd := (div_le_iff₀ (by positivity : 0<8*((15/8-t)^2-d^2))).mp bounded
  have ex := mul_pos hr (mul_pos (sub_pos.mpr hdw) (add_pos hdp hw))
  nlinarith only [bd, hwid, hdw, ex]

/-- True-model lower bound. Local curvature/support enclosures and location of
the active strip are hypotheses; arbitrary decoder feasibility and continuum
polynomial boundedness are NOT relaxed to an affine-cover assumption. -/
theorem true_read_count {n : ℕ} (P : Fin n→Probe) (hp : ∀i,(P i).Admissible)
    {ε r A B T L U j s c : ℝ} (he : 0<ε) (hr : 0<r) (hf : feasible P ε r)
    (hB : 0<B) (hBA : B<A) (hL : 0<L) (hLU : L≤U)
    (hwidth : (16/3)*(U-L)<2*c)
    (hactive : ∀ x, L≤x → x≤U → T-x<15/8 ∧ levelwidth r (T-x)<T-x+3/4 ∧ levelwidth r (T-x)<3/4-(T-x))
    (hpos : ∀ x, L≤x → x≤U → c≤gate ε r (T-x))
    (hlow : ∀ x, L≤x → x≤U → B*x^2/2≤gate ε r (T-x)-(j+s*x))
    (hupp : ∀ i x, L≤x → x≤U → |(P i).resp (T-x)|-(j+s*x)≤A*x^2/2) :
    Real.log (U/L)/Real.log (Q A B) ≤ n := by
  apply actual_menu_log_lower P hp hB hBA hL hLU hwidth hpos hlow hupp
  intro x hx hx'
  obtain ⟨ht,ha,hb⟩ := hactive x hx hx'
  exact true_gate_coverage P he hr hf ht ha hb

end
end QStrip
