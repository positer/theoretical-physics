import Hardware
open SACQ SACQHardware
noncomputable section
namespace SACQHardware

/-- Exact continuous admissibility bounds imply the cubic-coefficient bound, including
quartics with arbitrary lower and quartic coefficients. -/
theorem sharpCubic (c d e B A : ℝ) (h : hw c d e B A) : |B| ≤ 4 := by
  have a := abs_le.mp (h 1 (by norm_num) (by norm_num))
  have b := abs_le.mp (h (-1) (by norm_num) (by norm_num))
  have k := abs_le.mp (h (1/2) (by norm_num) (by norm_num))
  have l := abs_le.mp (h (-(1/2)) (by norm_num) (by norm_num))
  norm_num [q] at a b k l
  apply abs_le.mpr
  constructor <;> linarith [a.1,a.2,b.1,b.2,k.1,k.2,l.1,l.2]

def achievable (ε r : ℝ) : Prop := ∃ c d e B A : ℝ, hw c d e B A ∧
  ∃ f : ℝ→ℝ, ∀ s : Two, ok s → ∀ y : ℝ,
  |y-integral s (q c d e B A)| ≤ ε → |f y-holdout 2 s| ≤ r

theorem sharpSaturated (ε r : ℝ) (he : (3/4:ℝ) ≤ ε) :
    achievable ε r ↔ 1/63 ≤ r := by
  constructor
  · intro H
    obtain ⟨c,d,e,B,A,h,crit⟩ := (hardwareRisk ε r (by linarith)).mp H
    obtain ⟨bl,bu⟩ := abs_le.mp (sharpCubic c d e B A h)
    have pair := crit (-(3/4)) (3/4) (by norm_num [I]) (by norm_num [I]) (by
      apply abs_le.mpr
      constructor <;> nlinarith)
    norm_num [rfun] at pair
    linarith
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

theorem cubicAllowed : hw 0 (-3) 0 4 0 := by
  intro x xl xu
  have u := mul_nonneg (show 0≤1-x by linarith) (sq_nonneg (2*x+1))
  have l := mul_nonneg (show 0≤1+x by linarith) (sq_nonneg (2*x-1))
  apply abs_le.mpr
  constructor <;> unfold q <;> nlinarith

private theorem targetGap (t v D : ℝ) (_ht : I t) (hv : I v)
    (ord : t≤v) (hD : v-t≤D) :
    rfun v-rfun t ≤ 16*D/(18*(18+16*D)) := by
  have du : 0 < 30-16*v := by linarith [hv.2]
  have dl : 0 < 30-16*t := by linarith [_ht.2]
  have sd : 0 ≤ v-t := sub_nonneg.mpr ord
  have d0 : 0 ≤ D := sd.trans hD
  have A : 18 ≤ 30-16*v := by linarith [hv.2]
  have B : 18+16*(v-t) ≤ 30-16*t := by linarith
  have p : 18*(18+16*(v-t)) ≤ (30-16*v)*(30-16*t) :=
    mul_le_mul A B (by linarith) du.le
  calc
    _ = 16*(v-t)/((30-16*v)*(30-16*t)) := by unfold rfun; field_simp; ring
    _ ≤ 16*(v-t)/(18*(18+16*(v-t))) := by
      apply div_le_div_of_nonneg_left (by linarith) (by positivity) p
    _ ≤ 16*D/(18*(18+16*D)) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith

/-- For every noise below 3/4 the feasible physical cubic already improves strictly on
the saturated minimax radius. We do not assert this cubic is optimal below threshold. -/
theorem subThreshold (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε < 3/4) :
    ∃ r : ℝ, r < 1/63 ∧ achievable ε r := by
  let D := 2*ε
  have d0 : 0≤D := by dsimp [D]; linarith
  let r := 8*D/(18*(18+16*D))
  refine ⟨r,?_,(hardwareRisk ε r h0).mpr ?_⟩
  · dsimp [r]
    apply (div_lt_iff₀ (by positivity)).mpr
    dsimp [D]; linarith
  · refine ⟨0,-3,0,4,0,cubicAllowed,?_⟩
    intro t v ht hv h
    have h' : |v-t|≤D := by convert h using 1; ring_nf
    have δ := abs_le.mp h'
    have twice : 2*r = 16*D/(18*(18+16*D)) := by dsimp [r]; ring
    have r0 : 0 ≤ r := by dsimp [r]; positivity
    have nonnegDiff (a b : ℝ) (ia : I a) (ib : I b) (h : a≤b) : rfun a≤rfun b := by
      unfold rfun
      apply add_le_add_right
      apply one_div_le_one_div_of_le (by linarith [ib.2]) (by linarith)
    rcases le_total t v with ht'|hv'
    · rw [abs_of_nonneg (sub_nonneg.mpr (nonnegDiff t v ht hv ht')),twice]
      exact targetGap t v D ht hv ht' δ.2
    · rw [abs_of_nonpos (sub_nonpos.mpr (nonnegDiff v t hv ht hv')),neg_sub,twice]
      exact targetGap v t D hv ht hv' (by linarith [δ.1])

-- Entire admissible continuum versus a genuinely attained support at v=1/5.
theorem rationalSupport (c d e B A : ℝ) (h : hw c d e B A) :
    |B+26/125*A| ≤ 15625/3744 := by
  have a := abs_le.mp (h (-1) (by norm_num) (by norm_num))
  have b := abs_le.mp (h (-47/125) (by norm_num) (by norm_num))
  have k := abs_le.mp (h (73/125) (by norm_num) (by norm_num))
  have l := abs_le.mp (h 1 (by norm_num) (by norm_num))
  norm_num [q] at a b k l
  apply abs_le.mpr
  constructor <;> linarith [a.1,a.2,b.1,b.2,k.1,k.2,l.1,l.2]

theorem rationalSupportAttained : ∃ c d e B A : ℝ, hw c d e B A ∧
    B+26/125*A=15625/3744 ∧ A=B*(125/286) := by
  refine ⟨467875/1168128,-126947/44928,-33625/16224,171875/44928,1953125/1168128,?_,by norm_num,by norm_num⟩
  intro x xl xu
  have u := mul_nonneg (mul_nonneg (show 0≤1-x by linarith) (sq_nonneg (125*x+47))) (show 0≤125*x+317 by linarith)
  have l := mul_nonneg (mul_nonneg (show 0≤1+x by linarith) (sq_nonneg (125*x-73))) (show 0≤125*x+307 by linarith)
  apply abs_le.mpr; constructor <;> unfold q <;> nlinarith

#print axioms sharpCubic
#print axioms sharpSaturated
#print axioms cubicAllowed
#print axioms subThreshold
#print axioms rationalSupport
#print axioms rationalSupportAttained
end SACQHardware
