import Lower
namespace BandADC
theorem chooseMesh {w W : ℝ} (hw : 0<w) (hW : 0≤W) (k : ℕ) (c : ℝ) (hc : 0<c)
    (A : ℝ) (hA : 0<A) (hx : A=(k:ℝ)+c) :
    ∃ h : ℝ, 0≤h ∧ (k:ℝ)*h≤W ∧ h≤ w/A ∧
      w-(k:ℝ)*h ≤ c * max (w/A) ((w-W)/c) := by
  by_cases hk : k=0
  · subst k
    refine ⟨0,le_rfl,by simpa using hW,(div_pos hw hA).le,?_⟩
    simp only [Nat.cast_zero,zero_mul,sub_zero] at hx ⊢
    have hx' : A=c := by simpa using hx
    rw [hx']
    have h := mul_le_mul_of_nonneg_left (le_max_left (w/c) ((w-W)/c)) hc.le
    have hh : c*(w/c)=w := by field_simp
    linarith
  · have hk' : 0<(k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    let h := min (W/(k:ℝ)) (w/A)
    have h₁ : h≤W/(k:ℝ) := min_le_left _ _
    have h₂ : h≤w/A := min_le_right _ _
    refine ⟨h,le_min (div_nonneg hW hk'.le) (div_nonneg hw.le hA.le),
      by have := (le_div_iff₀ hk').mp h₁; linarith only [this,mul_comm h (k:ℝ)],h₂,?_⟩
    rcases le_total (W/(k:ℝ)) (w/A) with hh|hh
    · have eh : h=W/(k:ℝ) := min_eq_left hh
      have e' : (k:ℝ)*h=W := by rw [eh]; field_simp
      have h := mul_le_mul_of_nonneg_left (le_max_right (w/A) ((w-W)/c)) hc.le
      rw [e']; have e' : c*((w-W)/c)=w-W := by field_simp
      linarith
    · have eh : h=w/A := min_eq_right hh
      have h := mul_le_mul_of_nonneg_left (le_max_left (w/A) ((w-W)/c)) hc.le
      have e' : w-(k:ℝ)*(w/A)=c*(w/A) := by
        field_simp; rw [hx]; ring
      rw [eh,e']; exact h
end BandADC

