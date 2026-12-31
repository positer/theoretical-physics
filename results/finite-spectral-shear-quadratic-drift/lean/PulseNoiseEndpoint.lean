import PulseNoise
noncomputable section
namespace PulseLC
open PhaseLC RetainedLC SignedLC ClockLC
variable {A : Type*}

/-- At each of the eight scalar readouts (two axes x two modes x two
signed angular differences), deterministic raw complex additive error η
gives an error no larger than arcsin(η/v)/(Tp). -/
theorem actual_noisy_readX (P : Device A) (D : Drift) (Y : Measured) (T : ℝ) (ht : 0<T)
    (p : ℤ) (hp : 0<p) (m : Mode) (l : ℤ) (c : Mode) (hj : 0<P.J) (hn : narrow P l)
    (vis : ∀ j ≤ 2, bg P T j m l ≠ 0) (g w : ℂ) (law : gainLaw D m l c g w)
    (κ v η : ℝ) (hη : 0≤η) (hlt : η<v)
    (bright : sixAll (fun z => v≤‖z‖) (pick (raw P D T p) m l c))
    (noise : sixPair (fun x y => ‖y-x‖≤η) (pick (raw P D T p) m l c) (pick Y m l c))
    (margin : |-(8*T*(p:ℝ)*H P m l c)| ≤ Real.pi-κ)
    (safe : 8*Real.arcsin (η/v)<κ) :
    |readX Y T p m l c-H P m l c| ≤ Real.arcsin (η/v)/(T*(p:ℝ)) := by
  have H0 := six_angle_estimate _ _ _ _ _ _ hη hlt bright noise
      (by rw [pick_actual,raw_curvature P D T p m l c hj hn vis g w law]) margin safe
  rw [pick_actual] at H0
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp
  let d := 8*T*(p:ℝ)
  have dp : 0<d := by dsimp [d]; positivity
  have dd := ne_of_gt dp
  change |-(curvature Y m l c).arg/d-H P m l c| ≤ _
  rw [show -(curvature Y m l c).arg/d-H P m l c =
       -((curvature Y m l c).arg-(-(d*H P m l c)))/d by field_simp; ring,
      abs_div,abs_neg,abs_of_pos dp, div_le_iff₀ dp]
  convert H0 using 1
  dsimp [d]; field_simp

/-- Deterministic linear decoding bounds of the symmetric/antisymmetric
combinations. In particular a scalar error ε does not need a factor two
after the midpoint, and gives ε/|k| on u=G h. -/
theorem mid_noise (x y x' y' ε : ℝ) (hx : |x'-x|≤ε) (hy : |y'-y|≤ε) :
    |(x'+y')/2-(x+y)/2| ≤ ε := by
  obtain ⟨a,b⟩ := abs_le.mp hx; obtain ⟨c,d⟩ := abs_le.mp hy
  apply abs_le.mpr; constructor <;> linarith

theorem diff_noise (x y x' y' ε k : ℝ) (hk : k≠0) (hx : |x'-x|≤ε) (hy : |y'-y|≤ε) :
    |(y'-x')/(2*k)-(y-x)/(2*k)| ≤ ε/|k| := by
  obtain ⟨a,b⟩ := abs_le.mp hx; obtain ⟨c,d⟩ := abs_le.mp hy
  have h : |(y'-x')-(y-x)| ≤ 2*ε := by apply abs_le.mpr; constructor <;> linarith
  rw [← sub_div,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    div_le_div_iff₀ (mul_pos (by norm_num) (abs_pos.mpr hk)) (abs_pos.mpr hk)]
  exact le_trans (mul_le_mul_of_nonneg_right h (abs_nonneg _)) (by apply le_of_eq; ring)

theorem metric_noise_operator (a b d ε x y : ℝ) (ha : |a| ≤ ε) (hb : |b| ≤ ε) (hd : |d| ≤ ε) :
    (a*x+b*y)^2+(b*x+d*y)^2 ≤ (2*ε)^2*(x^2+y^2) := by
  have he := (abs_nonneg a).trans ha
  have H (s : ℝ) (hs : |s|≤ε) : s^2 ≤ ε^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg s) he).mpr hs
  have h1 := mul_le_mul_of_nonneg_right (H a ha) (sq_nonneg x)
  have h2 := mul_le_mul_of_nonneg_right (H b hb) (sq_nonneg x)
  have h3 := mul_le_mul_of_nonneg_right (H b hb) (sq_nonneg y)
  have h4 := mul_le_mul_of_nonneg_right (H d hd) (sq_nonneg y)
  nlinarith only [h1,h2,h3,h4,sq_nonneg (a*x-b*y),sq_nonneg (b*x-d*y)]

end PulseLC
