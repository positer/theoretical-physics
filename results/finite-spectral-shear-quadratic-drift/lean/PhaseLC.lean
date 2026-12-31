import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open scoped BigOperators
namespace PhaseLC

def cis (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)
theorem cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  rw [cis, Complex.ofReal_add, add_mul, Complex.exp_add]; rfl
@[simp] theorem cis_norm (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x
@[simp] theorem cis_ne (x : ℝ) : cis x ≠ 0 := Complex.exp_ne_zero _
theorem cis_euler (x : ℝ) : cis x = (Real.cos x : ℂ) + (Real.sin x : ℂ)*Complex.I := by
  simp only [cis, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
theorem cis_mul_neg (x : ℝ) : cis x * cis (-x) = 1 := by
  rw [← cis_add]; simp [cis]
theorem cis_neg_mul (x : ℝ) : cis (-x) * cis x = 1 := by
  rw [mul_comm]; exact cis_mul_neg x

/-- Column-stochastic probabilities for physical devices satisfy 0≤p,q≤1;
the sum identity actually holds for arbitrary real p,q. -/
def mix (p q : ℝ) (v w : ℂ) : ℂ × ℂ :=
  ((p:ℂ)*v+(q:ℂ)*w, (1-(p:ℂ))*v+(1-(q:ℂ))*w)
theorem mix_sum (p q : ℝ) (v w : ℂ) :
    (mix p q v w).1 + (mix p q v w).2 = v+w := by unfold mix; dsimp; ring
def raw (A : ℂ) (x φ p q : ℝ) := mix p q (A*cis (-(x+φ))) (A*cis (x+φ))
def halfSum (z : ℂ × ℂ) : ℂ := (z.1+z.2)/2
def C (A : ℂ) (x : ℝ) : ℂ := A * (Real.cos x : ℂ)
theorem physical_halfSum (A : ℂ) (x φ p q : ℝ) : halfSum (raw A x φ p q) = C A (x+φ) := by
  simp only [halfSum, raw, mix_sum, cis_euler, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, C]
  ring
def D (z : ℂ × ℂ) : ℂ := (z.1-z.2)/2
theorem balanced_difference (A : ℂ) (x β : ℝ) :
  D (raw A x 0 ((1+β)/2) ((1-β)/2)) =
   -(A * (β : ℂ) * (Real.sin x : ℂ) * Complex.I) := by
  simp only [D, raw, mix, add_zero, cis_euler, Real.cos_neg, Real.sin_neg]
  push_cast; ring
theorem initial_ratio (A : ℂ) (x β : ℝ) (hA : A ≠ 0) (hc : Real.cos x ≠ 0) :
  Complex.I * D (raw A x 0 ((1+β)/2) ((1-β)/2)) /
      halfSum (raw A x 0 ((1+β)/2) ((1-β)/2)) =
  ((β * Real.tan x : ℝ) : ℂ) := by
  rw [balanced_difference, physical_halfSum, add_zero, C, Real.tan_eq_sin_div_cos]
  simp only [Complex.ofReal_mul,Complex.ofReal_div]
  have hcz : (Real.cos x : ℂ) ≠ 0 := by exact_mod_cast hc
  have hii := Complex.I_sq
  field_simp [hA,hcz]; ring_nf; simp [hii]

/-- Opposite displacements happen BEFORE stochastic label mixing. -/
theorem control_shift (A : ℂ) (x φ p q : ℝ) :
  mix p q ((A*cis (-x))*cis (-φ)) ((A*cis x)*cis φ) = raw A x φ p q := by
  simp only [raw, neg_add, cis_add, mul_assoc]

def quadrature (z0 zφ : ℂ) (φ : ℝ) : ℂ :=
  (z0 * (Real.cos φ : ℂ) - zφ) / (Real.sin φ : ℂ)
theorem quadrature_exact (A : ℂ) (x φ : ℝ) (hs : Real.sin φ ≠ 0) :
  quadrature (C A x) (C A (x+φ)) φ = A * (Real.sin x : ℂ) := by
  have h : (Real.sin φ : ℂ) ≠ 0 := by exact_mod_cast hs
  simp only [quadrature,C,Real.cos_add,Complex.ofReal_sub,Complex.ofReal_mul]; field_simp [h]; ring
theorem angle_quotient (A : ℂ) (x φ : ℝ) (hs : Real.sin φ ≠ 0) (ha : A ≠ 0) :
  (C A x + quadrature (C A x) (C A (x+φ)) φ * Complex.I) /
    (C A x - quadrature (C A x) (C A (x+φ)) φ * Complex.I) = cis (2*x) := by
  rw [quadrature_exact A x φ hs, show 2*x=x+x by ring, cis_add]
  have e1 : C A x + A*(Real.sin x : ℂ)*Complex.I = A*cis x := by rw [cis_euler, C]; ring
  have e2 : C A x - A*(Real.sin x : ℂ)*Complex.I = A*cis (-x) := by
    rw [cis_euler, Real.sin_neg, Real.cos_neg, C]; push_cast; ring
  rw [e1,e2]; apply (div_eq_iff (mul_ne_zero ha (cis_ne _))).2
  calc
    A * cis x = (A*cis x)*(cis x*cis (-x)) := by rw [cis_mul_neg, mul_one]
    _ = _ := by ring

theorem det_exact (A B : ℂ) (x y φ : ℝ) :
  C A x * C B (y+φ) - C A (x+φ)*C B y =
      A*B*(Real.sin φ : ℂ)*(Real.sin (x-y) : ℂ) := by
  simp only [C,Real.sin_sub,Real.cos_add]; push_cast; ring
theorem C_bound (A : ℂ) (x : ℝ) : ‖C A x‖ ≤ ‖A‖ := by
  rw [C, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) (norm_nonneg A)

/-- Evidence-level stability for two arbitrary candidate sources, possibly with different complex gains,
but each candidate uses its same gains across the reference and shifted captures. -/
theorem sin_pair_bound {A B : ℂ} {x y φ ε : ℝ} (hb : B ≠ 0)
    (h0 : ‖C A x - C B y‖ ≤ ε) (h1 : ‖C A (x+φ) - C B (y+φ)‖ ≤ ε) :
    ‖A‖ * |Real.sin φ| * |Real.sin (x-y)| ≤ 2*ε := by
  have e : 0 ≤ ε := (norm_nonneg _).trans h0
  have id : C A x * C B (y+φ) - C A (x+φ)*C B y =
    (C A x-C B y)*C B (y+φ) - (C A (x+φ)-C B (y+φ))*C B y := by ring
  have t := norm_sub_le ((C A x-C B y)*C B (y+φ)) ((C A (x+φ)-C B (y+φ))*C B y)
  rw [← id, det_exact, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, norm_mul, norm_mul] at t
  have u := mul_le_mul h0 (C_bound B (y+φ)) (norm_nonneg _) e
  have v := mul_le_mul h1 (C_bound B y) (norm_nonneg _) e
  apply le_of_mul_le_mul_right (a := ‖B‖) _ (norm_pos_iff.mpr hb)
  nlinarith only [t,u,v]

theorem phase_pair_bound {A B : ℂ} {x y φ ε v : ℝ} (hb : B ≠ 0)
    (h0 : ‖C A x-C B y‖ ≤ ε) (h1 : ‖C A (x+φ)-C B (y+φ)‖ ≤ ε)
    (hsep : |x-y| ≤ Real.pi/2) (hv : 0 < v) (hvis : v ≤ ‖A‖) (hs : Real.sin φ ≠ 0) :
    |x-y| ≤ Real.pi*ε/(v*|Real.sin φ|) := by
  have sm := sin_pair_bound hb h0 h1
  have hm := Real.mul_abs_le_abs_sin hsep
  have hp := Real.pi_pos
  have hs' := abs_pos.mpr hs
  have hh := mul_le_mul_of_nonneg_left hm (mul_nonneg hv.le hs'.le)
  have hv' := mul_le_mul_of_nonneg_right hvis hs'.le
  have hv'' := mul_le_mul_of_nonneg_right hv' (abs_nonneg (Real.sin (x-y)))
  have sh : v * |Real.sin φ| * (2 / Real.pi * |x-y|) ≤ 2 * ε := hh.trans (hv''.trans sm)
  apply (le_div_iff₀ (mul_pos hv hs')).2
  field_simp [ne_of_gt hp] at sh
  nlinarith only [sh]

/-- Arbitrary mixing coefficients may even change between controls and candidates. -/
theorem raw_pair_bound {A B : ℂ} {x y φ ε v : ℝ}
    (p q r s p' q' r' s' : ℝ) (hb : B ≠ 0)
    (h0 : ‖halfSum (raw A x 0 p q)-halfSum (raw B y 0 p' q')‖ ≤ ε)
    (h1 : ‖halfSum (raw A x φ r s)-halfSum (raw B y φ r' s')‖ ≤ ε)
    (hsep : |x-y| ≤ Real.pi/2) (hv : 0 < v) (hvis : v ≤ ‖A‖) (hs : Real.sin φ ≠ 0) :
    |x-y| ≤ Real.pi*ε/(v*|Real.sin φ|) := by
  simp only [physical_halfSum,add_zero] at h0 h1
  exact phase_pair_bound hb h0 h1 hsep hv hvis hs

theorem raw_half_error (z w : ℂ × ℂ) (η : ℝ)
    (h1 : ‖z.1-w.1‖ ≤ η) (h2 : ‖z.2-w.2‖ ≤ η) : ‖halfSum z-halfSum w‖ ≤ η := by
  rw [halfSum,halfSum, ← sub_div, norm_div]
  have id : z.1+z.2-(w.1+w.2)=(z.1-w.1)+(z.2-w.2) := by ring
  rw [id]; norm_num; linarith [norm_add_le (z.1-w.1) (z.2-w.2)]

end PhaseLC
