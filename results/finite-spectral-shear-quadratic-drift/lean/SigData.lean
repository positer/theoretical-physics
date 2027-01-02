import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open scoped BigOperators
namespace S5
abbrev I := Fin 5
abbrev Mask := Fin 32
def active (A : Mask) (j : I) : ℤ := if A.val.testBit j.val then 1 else 0
def count (A : Mask) : ℤ := ∑ j : I, active A j
def pick (m : Mask) : I := 
 if m.val = 0 then 0 else
 if m.val = 1 then 0 else
 if m.val = 2 then 1 else
 if m.val = 3 then 3 else
 if m.val = 4 then 2 else
 if m.val = 5 then 1 else
 if m.val = 6 then 4 else
 if m.val = 7 then 1 else
 if m.val = 8 then 3 else
 if m.val = 9 then 4 else
 if m.val = 10 then 2 else
 if m.val = 11 then 3 else
 if m.val = 12 then 0 else
 if m.val = 13 then 0 else
 if m.val = 14 then 2 else
 if m.val = 15 then 4 else
 if m.val = 16 then 4 else
 if m.val = 17 then 2 else
 if m.val = 18 then 0 else
 if m.val = 19 then 0 else
 if m.val = 20 then 3 else
 if m.val = 21 then 2 else
 if m.val = 22 then 4 else
 if m.val = 23 then 3 else
 if m.val = 24 then 1 else
 if m.val = 25 then 4 else
 if m.val = 26 then 1 else
 if m.val = 27 then 2 else
 if m.val = 28 then 3 else
 if m.val = 29 then 1 else
 if m.val = 30 then 0 else
 0
def idx (m : Mask) (k j : I) : I := k*(j-pick m)
-- 4 Re(ζ^p) = a + b√5; Im = c sin(2π/5) + d sin(4π/5)
def a (p : I) : ℤ := if p=0 then 4 else -1
def b (p : I) : ℤ := if p=0 then 0 else if p=1 ∨ p=4 then 1 else -1
def c (p : I) : ℤ := if p=1 then 1 else if p=4 then -1 else 0
def d (p : I) : ℤ := if p=2 then 1 else if p=3 then -1 else 0
def row (A : Mask) (k : I) (f : I → ℤ) := ∑ j : I, active A j * f (idx A k j)
def sign (A : Mask) (k : I) : ℤ :=
 if 4*row A k a+9*row A k b < 0 then -1 else 1
def col (A : Mask) (j : I) (f : I→ℤ) := ∑ k : I, sign A k * f (idx A k j)
def obj (A : Mask) (f : I→ℤ) := ∑ k : I, sign A k * row A k f
def valA (n : ℤ) : ℤ := if n=0 then 0 else if n=1 ∨ n=5 then 20 else if n=4 then 32 else 4*n
def valB (n : ℤ) : ℤ := if n=2 ∨ n=3 then 8 else 0
-- Positivity certificate throughout 2 ≤ √5 ≤ 5/2.
def pos (x y : ℤ) : Prop := 0 ≤ x+2*y ∧ 0 ≤ 2*x+5*y
instance (x y : ℤ) : Decidable (pos x y) := inferInstanceAs (Decidable (_ ∧ _))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem certificate : ∀ (A : Mask),
 (∀ k, row A k c = 0 ∧ row A k d = 0 ∧ pos (sign A k * row A k a) (sign A k * row A k b)) ∧
 (∀ j, col A j c = 0 ∧ col A j d = 0 ∧ (active A j = 1 → pos (col A j a) (col A j b))) ∧
 (obj A a = valA (count A) ∧ obj A b = valB (count A)) := by decide +kernel
end S5
namespace S5
noncomputable def evalR (v w : ℤ) : ℝ := (v + w * Real.sqrt 5)/4
theorem evalpos {v w : ℤ} (h : pos v w) : 0 ≤ evalR v w := by
 obtain ⟨h₁,h₂⟩ := h
 have h₁' : (0:ℝ) ≤ v + 2*(w:ℝ) := by exact_mod_cast h₁
 have h₂' : (0:ℝ) ≤ 2*(v:ℝ)+5*(w:ℝ) := by exact_mod_cast h₂
 have hs := Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ))
 have hs₀ := Real.sqrt_nonneg (5:ℝ)
 have hsl : 2 ≤ Real.sqrt 5 := by nlinarith
 have hsu : Real.sqrt 5 ≤ 5/2 := by nlinarith
 unfold evalR
 by_cases hp : (0:ℝ) ≤ w
 · nlinarith [mul_nonneg hp (sub_nonneg.mpr hsl)]
 · nlinarith [mul_nonneg (neg_nonneg.mpr (le_of_not_ge hp)) (sub_nonneg.mpr hsu)]
end S5
