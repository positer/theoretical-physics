import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Exact distinguishability for two independently calibrated cosine bands.
All gain, offset, phase, permutation and noise choices are nuisance parameters. -/
namespace BandCal

noncomputable section
abbrev Angle := ℝ × ℝ
abbrev Trace := Angle → ℝ

structure Cal where
  gain : ℝ
  gain_pos : 0 < gain
  base : ℝ
  ox : ℝ
  oy : ℝ
  swap : Bool

def wx (p : ℝ) (s : Bool) : ℝ := if s then 1-p else p

def signal (p : ℝ) (c : Cal) (t : Angle) : ℝ :=
  c.base + c.gain * wx p c.swap * Real.cos (t.1 - c.ox) +
    c.gain * (1-wx p c.swap) * Real.cos (t.2 - c.oy)

def Near (p η : ℝ) (c : Cal) (y : Trace) : Prop :=
  ∀ t, |y t - signal p c t| ≤ η * c.gain

def Compatible (p η : ℝ) (y : Trace) : Prop := ∃ c, Near p η c y

def Ambiguous (p q η : ℝ) : Prop := ∃ y, Compatible p η y ∧ Compatible q η y

def thres (p q : ℝ) : ℝ := (p-q)/(p+q)

/-- For any two functions with *different* noise bounds the full pointwise
tubes intersect exactly when each pointwise distance is bounded by the
sum of the radii. The same trace is used at every comparison. -/
theorem tubes {X : Type*} (f g : X → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∃ y : X → ℝ, (∀ i, |y i-f i| ≤ a) ∧ (∀ i, |y i-g i| ≤ b)) ↔
      ∀ i, |f i-g i| ≤ a+b := by
  constructor
  · rintro ⟨y, hy, h'⟩ i
    have h := abs_add_le (f i-y i) (y i-g i)
    rw [sub_add_sub_cancel] at h
    exact h.trans (add_le_add (by simpa only [abs_sub_comm (f i) (y i)] using hy i) (h' i))
  · intro h
    refine ⟨fun i => max (f i-a) (g i-b), ?_, ?_⟩
    · intro i
      rcases abs_le.mp (h i) with ⟨hl, _⟩
      apply abs_le.mpr
      constructor
      · linarith [le_max_left (f i-a) (g i-b)]
      · have hmax : max (f i-a) (g i-b) ≤ f i+a := max_le (by linarith) (by linarith)
        linarith
    · intro i
      rcases abs_le.mp (h i) with ⟨_, hu⟩
      apply abs_le.mpr
      constructor
      · linarith [le_max_right (f i-a) (g i-b)]
      · have hmax : max (f i-a) (g i-b) ≤ g i+b := max_le (by linarith) (by linarith)
        linarith

/-- Sorted masses cannot increase the l1 matching cost (a two-point
rearrangement inequality, valid also when two coordinates coincide). -/
theorem pair_sort {a b c d : ℝ} (hab : b ≤ a) (hcd : d ≤ c) :
    |a-c|+|b-d| ≤ |a-d|+|b-c| := by
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

/-- Sharp dual certificate. Units are scaled; no division by a possible
singular coefficient or use of a calibrator chosen from the true data. -/
theorem sum_bound {p q A B : ℝ} (hpq : 1 ≤ p+q) (hp : p ≤ 1) (hq : q ≤ 1) :
    (p-q)*(A+B) ≤ (p+q) * (|A*p-B*q|+|A*(1-p)-B*(1-q)|) := by
  let x := A*p-B*q
  let y := A*(1-p)-B*(1-q)
  change (p-q)*(A+B) ≤ (p+q)*(|x|+|y|)
  have hx : (2-p-q)*x ≤ (p+q)*|x| := calc
    _ ≤ (2-p-q)*|x| := mul_le_mul_of_nonneg_left (le_abs_self x) (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg x)
  have hy : (p+q)*(-y) ≤ (p+q)*|y| :=
    mul_le_mul_of_nonneg_left (neg_le_abs y) (by linarith)
  calc
    _ = (2-p-q)*x+(p+q)*(-y) := by dsimp [x,y]; ring
    _ ≤ _ := by linarith

/-- Independently shifted sinusoid difference has a real positive sample
at least the absolute amplitude difference. This is a physical angle, not
a freely chosen sign imposed on each input signal. -/
theorem one_angle {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u v : ℝ) :
    ∃ t : ℝ, |a-b| ≤ a*Real.cos (t-u)-b*Real.cos (t-v) := by
  rcases le_total b a with h|h
  · refine ⟨u, ?_⟩
    rw [sub_self, Real.cos_zero, mul_one, abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one (u-v)) hb]
  · refine ⟨v+Real.pi, ?_⟩
    rw [show v+Real.pi-v=Real.pi by ring, Real.cos_pi, abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (v+Real.pi-u)) ha]

end
end BandCal
