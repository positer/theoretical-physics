import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Genuine bounded quartic responses and the harmonic-mean obstruction. -/
namespace QStrip
noncomputable section

structure Probe where
  c : ℝ
  d : ℝ
  e : ℝ
  b : ℝ
  a : ℝ

def Probe.eval (p : Probe) (x : ℝ) :=
  p.c + p.d*x + p.e*x^2 + p.b*x^3 + p.a*x^4

def Probe.Admissible (p : Probe) :=
  ∀ x : ℝ, -1 ≤ x → x ≤ 1 → |p.eval x| ≤ 1

def Probe.mean (p : Probe) (t : ℝ) :=
  p.c + p.e/4 + p.a/16 + (p.b*t+p.a*t^2)/4

def Probe.resp (p : Probe) (t : ℝ) := (p.b+2*t*p.a)/4

theorem physical_chord (p : Probe) (t d : ℝ) :
    p.mean (t+d)-p.mean (t-d) = 2*d*p.resp t := by
  unfold Probe.mean Probe.resp; ring

/-- A simple physical uniform coefficient bound; sharp Chebyshev constants unnecessary. -/
theorem physical_quartic_coeff (p : Probe) (hp : p.Admissible) :
    |p.a| ≤ 32/3 := by
  have h1 := abs_le.mp (hp 1 (by norm_num) (by norm_num))
  have hm1 := abs_le.mp (hp (-1) (by norm_num) (by norm_num))
  have h2 := abs_le.mp (hp (1/2) (by norm_num) (by norm_num))
  have hm2 := abs_le.mp (hp (-1/2) (by norm_num) (by norm_num))
  have h0 := abs_le.mp (hp 0 (by norm_num) (by norm_num))
  unfold Probe.eval at *
  apply abs_le.mpr; constructor <;> linarith [h1.1,h1.2,hm1.1,hm1.2,h2.1,h2.2,hm2.1,hm2.2,h0.1,h0.2]

theorem physical_lipschitz (p : Probe) (hp : p.Admissible) (t t' : ℝ) :
    |p.resp t-p.resp t'| ≤ (16/3)*|t-t'| := by
  have he : p.resp t-p.resp t' = p.a*(t-t')/2 := by unfold Probe.resp; ring
  rw [he, abs_div, abs_mul]; norm_num
  nlinarith [mul_le_mul_of_nonneg_right (physical_quartic_coeff p hp) (abs_nonneg (t-t'))]

/-- Two covered points have a common SIGN before subtracting the endpoint tangent. -/
theorem physical_common_sign (p : Probe) (hp : p.Admissible)
    {t u Ht Hu c : ℝ} (ht : c ≤ Ht) (hu : c ≤ Hu)
    (hnear : (16/3)*|t-u| < 2*c)
    (h1 : Ht ≤ |p.resp t|) (h2 : Hu ≤ |p.resp u|) :
    (Ht ≤ p.resp t ∧ Hu ≤ p.resp u) ∨ (Ht ≤ -p.resp t ∧ Hu ≤ -p.resp u) := by
  have h := abs_lt.mp ((physical_lipschitz p hp t u).trans_lt hnear)
  rw [le_abs] at h1 h2
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · exact Or.inl ⟨h1,h2⟩
  · exfalso; linarith [h.2]
  · exfalso; linarith [h.1]
  · exact Or.inr ⟨by linarith,by linarith⟩

def harmonic (x y : ℝ) := 2*x*y/(x+y)

theorem harmonic_mem {x y : ℝ} (hx : 0<x) (hxy : x ≤ y) :
    x ≤ harmonic x y ∧ harmonic x y ≤ y := by
  have hd : 0<x+y := by linarith
  unfold harmonic
  exact ⟨(le_div_iff₀ hd).2 (by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hxy)]),
    (div_le_iff₀ hd).2 (by nlinarith [mul_nonneg (hx.le.trans hxy) (sub_nonneg.mpr hxy)])⟩

/-- No differentiability, tangency, or assumption about which affine is optimal. -/
theorem harmonic_obstruction {A B m k x y : ℝ}
    (hx : 0<x) (hy : 0<y)
    (hxlow : B*x^2/2 ≤ m*x+k) (hylow : B*y^2/2 ≤ m*y+k)
    (hupper : m*harmonic x y+k ≤ A*(harmonic x y)^2/2) :
    B*(x+y)^2 ≤ 4*A*x*y := by
  have hd : 0 < x+y := add_pos hx hy
  have hxw := mul_le_mul_of_nonneg_left hxlow hy.le
  have hyw := mul_le_mul_of_nonneg_left hylow hx.le
  have hl : B*x*y/2 ≤ m*harmonic x y+k := by
    unfold harmonic
    rw [show m*(2*x*y/(x+y))+k = (m*(2*x*y)+k*(x+y))/(x+y) by field_simp]
    apply (le_div_iff₀ hd).2
    nlinarith only [hxw,hyw]
  have h := hl.trans hupper
  unfold harmonic at h
  rw [div_pow] at h
  have h' : (B*x*y)*(x+y)^2 ≤ A*(2*x*y)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hd)).1
    linarith [show A*((2*x*y)^2/(x+y)^2) = A*(2*x*y)^2/(x+y)^2 by ring]
  apply (le_of_mul_le_mul_right (a := x*y) _ (mul_pos hx hy))
  nlinarith only [h']

def Q (A B : ℝ) := (1+Real.sqrt (1-B/A))/(1-Real.sqrt (1-B/A))

theorem harmonic_ratio {A B x y : ℝ} (hB : 0<B) (hBA : B<A)
    (hx : 0<x) (hxy : x≤y) (h : B*(x+y)^2 ≤ 4*A*x*y) :
    y/x ≤ Q A B := by
  have hA : 0<A := hB.trans hBA
  have hb : 0 < B/A := div_pos hB hA
  have hb' : B/A < 1 := (div_lt_one hA).2 hBA
  let s := Real.sqrt (1-B/A)
  have hs : 0≤s := Real.sqrt_nonneg _
  have hs2 : s^2=1-B/A := Real.sq_sqrt (by linarith)
  have hs1 : s<1 := by nlinarith
  have hden : 0<1-s := by linarith
  have hpow : (y-x)^2 ≤ (s*(x+y))^2 := by
    apply (le_of_mul_le_mul_left (a := A) _ hA)
    have hsA : A*s^2=A-B := by rw [hs2]; field_simp
    rw [mul_pow,←mul_assoc,hsA]
    nlinarith only [h]
  have hlin : y-x ≤ s*(x+y) := by
    have hpos := mul_nonneg hs (by linarith : 0≤x+y)
    nlinarith [sq_nonneg (y-x-s*(x+y))]
  change y/x ≤ (1+s)/(1-s)
  apply (div_le_div_iff₀ hx hden).2
  linarith

end
end QStrip
