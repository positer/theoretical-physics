import PulseUpper
noncomputable section
namespace QuadLC
open PhaseLC RetainedLC SignedLC ClockLC PulseLC

def mag (w : Disp) := Real.sqrt (w.1^2+w.2^2)
theorem mag_pos (w : Disp) : 0≤mag w := Real.sqrt_nonneg _
theorem mag_sq (w : Disp) : (mag w)^2=w.1^2+w.2^2 := Real.sq_sqrt (by positivity)
theorem mag_zero_iff (w : Disp) : mag w=0 ↔ w=(0,0) := by
  constructor
  · intro h; have hs := mag_sq w; rw [h] at hs
    apply Prod.ext <;> dsimp <;> nlinarith [sq_nonneg w.1,sq_nonneg w.2]
  · rintro rfl; norm_num [mag]
theorem mag_inner (w z : Disp) : w.1*z.1+w.2*z.2 ≤ mag w * mag z := by
  have H : (w.1*z.1+w.2*z.2)^2 ≤ (mag w * mag z)^2 := by
    rw [mul_pow,mag_sq,mag_sq]; nlinarith only [sq_nonneg (w.1*z.2-w.2*z.1)]
  exact le_trans (le_abs_self _) ((sq_le_sq₀ (abs_nonneg _) (mul_nonneg (mag_pos _) (mag_pos _))).mp (by simpa using H))
theorem mag_add (w z : Disp) : mag (w+z)≤mag w+mag z := by
  apply (sq_le_sq₀ (mag_pos _) (add_nonneg (mag_pos _) (mag_pos _))).mp
  rw [mag_sq,add_sq,mag_sq,mag_sq]
  change (w.1+z.1)^2+(w.2+z.2)^2≤_
  nlinarith only [mag_inner w z]
theorem mag_neg (w : Disp) : mag (-w)=mag w := by simp [mag]
theorem mat_difference (a b d a' b' d' δ : ℝ) (ha : |a'-a|≤δ) (hb : |b'-b|≤δ)
    (hd : |d'-d|≤δ) (w : Disp) :
    mag (metric a' b' d' w - metric a b d w) ≤ 2*δ*mag w := by
  have h := metric_noise_operator _ _ _ _ w.1 w.2 ha hb hd
  have hp := (abs_nonneg (a'-a)).trans ha
  apply (sq_le_sq₀ (mag_pos _) (mul_nonneg (by positivity) (mag_pos w))).mp
  rw [mag_sq,mul_pow,mag_sq]
  change (a'*w.1+b'*w.2-(a*w.1+b*w.2))^2+(b'*w.1+d'*w.2-(b*w.1+d*w.2))^2≤_
  linarith only [h]
def lower (a b d lam : ℝ) :=
  ∀ w : Disp, lam*(w.1^2+w.2^2) ≤ w.1*(metric a b d w).1+w.2*(metric a b d w).2
theorem coercive_mag (a b d lam : ℝ) (h : lower a b d lam) (w : Disp) :
    lam*mag w≤mag (metric a b d w) := by
  by_cases hz : mag w=0
  · rw [hz,mul_zero]; exact mag_pos _
  have hpos : 0<mag w := lt_of_le_of_ne (mag_pos _) (Ne.symm hz)
  apply le_of_mul_le_mul_right (a:=mag w) _ hpos
  have H := (h w).trans (mag_inner w (metric a b d w))
  rw [← mag_sq w] at H
  nlinarith only [H]
theorem lower_estimate (a b d a' b' d' lam δ : ℝ) (h : lower a b d lam)
    (ha : |a'-a|≤δ) (hb : |b'-b|≤δ) (hd : |d'-d|≤δ) (w : Disp) :
    (lam-2*δ)*mag w ≤ mag (metric a' b' d' w) := by
  let g := metric a b d w; let k := metric a' b' d' w
  have tri := mag_add k (-(k-g))
  rw [mag_neg,show k + -(k-g)=g by abel] at tri
  dsimp [g,k] at tri
  linarith only [tri,mat_difference _ _ _ _ _ _ _ ha hb hd w,coercive_mag _ _ _ _ h w]
theorem nonsingular (a b d L : ℝ) (hL : 0<L) (gate : ∀ w, L*mag w ≤ mag (metric a b d w)) :
    a*d-b^2≠0 := by
  intro hz
  have inj0 (w : Disp) (hw : metric a b d w=(0,0)) : w=(0,0) := by
    have h := gate w
    rw [hw,(mag_zero_iff _).2 rfl] at h
    apply (mag_zero_iff _).1
    by_contra hne
    exact (not_lt_of_ge h) (mul_pos hL (lt_of_le_of_ne (mag_pos w) (Ne.symm hne)))
  have q := inj0 (-b,a) (by apply Prod.ext <;> simp [metric] <;> nlinarith [hz])
  have ha : a=0 := congrArg Prod.snd q
  have hb : b=0 := by have := congrArg Prod.fst q; dsimp at this; linarith
  have t := inj0 (1,0) (by simp [metric,ha,hb])
  have t' := congrArg Prod.fst t; norm_num at t'
theorem right_inverse (a b d : ℝ) (u : Disp) (det : a*d-b^2≠0) :
    metric a b d (inverseMetric a b d u) = u := by
  apply Prod.ext <;> simp only [inverseMetric,metric,← mul_div_assoc,← add_div] <;> apply (div_eq_iff det).2 <;> ring
theorem xy_error (k δ : ℝ) (hk : 0<k) (z : Disp)
    (hx : |z.1|≤δ/k) (hy : |z.2|≤δ/k) : mag z ≤ Real.sqrt 2 * δ/k := by
  have hδk := (abs_nonneg _).trans hx
  have hx' := (sq_le_sq₀ (abs_nonneg _) hδk).2 hx
  have hy' := (sq_le_sq₀ (abs_nonneg _) hδk).2 hy
  rw [sq_abs] at hx' hy'
  rw [show Real.sqrt 2*δ/k=Real.sqrt 2*(δ/k) by ring]
  apply (sq_le_sq₀ (mag_pos _) (mul_nonneg (Real.sqrt_nonneg _) hδk)).1
  rw [mag_sq,mul_pow,Real.sq_sqrt (by norm_num: (0:ℝ)≤2)]
  linarith
theorem actual_matrix_inverse (a b d a' b' d' lam δ k : ℝ) (w u' : Disp)
    (hk : 0<k) (gate : 2*δ<lam) (lo : lower a b d lam)
    (ha : |a'-a|≤δ) (hb : |b'-b|≤δ) (hd : |d'-d|≤δ)
    (hx : |u'.1-(metric a b d w).1|≤δ/k) (hy : |u'.2-(metric a b d w).2|≤δ/k) :
    a'*d'-b'^2≠0 ∧
    mag (inverseMetric a' b' d' u'-w) ≤
      (Real.sqrt 2*δ/k+2*δ*mag w)/(lam-2*δ) := by
  have low := lower_estimate a b d a' b' d' lam δ lo ha hb hd
  have det := nonsingular _ _ _ _ (sub_pos.mpr gate) low
  refine ⟨det,?_⟩
  let h' := inverseMetric a' b' d' u'
  let u := metric a b d w
  let K := metric a' b' d'
  have addid : K (h'-w)=(u'-u)+(-(K w-u)) := by
    have ri : K h'=u' := right_inverse _ _ _ _ det
    rw [← ri]; apply Prod.ext <;> dsimp [K,metric] <;> ring
  have t := mag_add (u'-u) (-(K w-u))
  rw [mag_neg,← addid] at t
  apply (le_div_iff₀ (sub_pos.mpr gate)).2
  have wu := xy_error k δ hk (u'-u) hx hy
  dsimp [K,u,h'] at t wu ⊢
  linarith only [t,wu,low (h'-w),mat_difference _ _ _ _ _ _ _ ha hb hd w]
end QuadLC
