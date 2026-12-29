import Threshold
open Set Finset MeasureTheory
namespace ARM05
noncomputable section

/-- Uniform separation on the count grid; n is a known upper bound on c/D. -/
theorem count_grid_gap (b c : ℕ) (n D : ℝ) (hd : 0 < D) (hbc : b < c)
    (hcap : (c:ℝ) ≤ n*D) :
    Real.exp (-n) / D ≤ Real.exp (-(b:ℝ)/D) - Real.exp (-(c:ℝ)/D) := by
  have hbc' : (b:ℝ) + 1 ≤ (c:ℝ) := by exact_mod_cast hbc
  have hq : Real.exp (-n) ≤ Real.exp (-(c:ℝ)/D) :=
    Real.exp_le_exp.mpr ((le_div_iff₀ hd).2 (by linarith))
  have hr : 1/D ≤ Real.exp (((c:ℝ) - b)/D) - 1 := by
    have hh := Real.add_one_le_exp (((c:ℝ) - b)/D)
    have he : 1/D ≤ ((c:ℝ) - b)/D := by apply div_le_div_of_nonneg_right _ hd.le; linarith
    linarith
  have hf : Real.exp (-(b:ℝ)/D) =
      Real.exp (-(c:ℝ)/D) * Real.exp (((c:ℝ) - b)/D) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hf]
  calc
    _ = Real.exp (-n) * (1/D) := by ring
    _ ≤ Real.exp (-(c:ℝ)/D) * (Real.exp (((c:ℝ) - b)/D)-1) :=
        mul_le_mul hq hr (by positivity) (Real.exp_pos _).le
    _ = _ := by ring

/-- Never assumes that the competing counts are the same: a real estimate closer than
    half the spacing to two grid points forces them to coincide. -/
theorem unique_fit (b c : ℕ) (x n D : ℝ) (hd : 0 < D)
    (hb : (b:ℝ) ≤ n*D) (hc : (c:ℝ) ≤ n*D)
    (hxb : |x - Real.exp (-(b:ℝ)/D)| < Real.exp (-n)/(2*D))
    (hxc : |x - Real.exp (-(c:ℝ)/D)| < Real.exp (-n)/(2*D)) : b = c := by
  have hx1 := abs_lt.mp hxb
  have hx2 := abs_lt.mp hxc
  have hh : Real.exp (-n)/D = 2 * (Real.exp (-n)/(2*D)) := by ring
  rcases lt_trichotomy b c with hl | he | hg
  · have h := count_grid_gap b c n D hd hl hc
    linarith
  · exact he
  · have h := count_grid_gap c b n D hd hg hb
    linarith

#print axioms count_grid_gap
#print axioms unique_fit
end
end ARM05

