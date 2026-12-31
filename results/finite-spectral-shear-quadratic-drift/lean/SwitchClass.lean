import SwitchLower
noncomputable section
namespace SwitchLC
open QuadLC PhaseLC
def Full (p : ℕ→ℤ) := ∀ dx : ℝ, fits (enc p dx) 4 ↔ ∃ k : ℤ, dx=k*Real.pi

theorem gcd_two_full (p : ℕ→ℤ) (hp : binary p) (a b : ℤ)
    (eq : a * coeff p 0 + b * coeff p 1 = 2) : Full p := by
  intro dx; constructor
  · intro h
    obtain ⟨k,hk⟩ := (grid_alias _ _ _ (by decide)).1 h 0 (by decide)
    obtain ⟨l,hl⟩ := (grid_alias _ _ _ (by decide)).1 h 1 (by decide)
    refine ⟨a*k+b*l,?_⟩
    have hh : (a:ℝ)*(coeff p 0:ℝ)+(b:ℝ)*(coeff p 1:ℝ)=2 := by exact_mod_cast eq
    push_cast; linear_combination (a:ℝ)/2*hk+(b:ℝ)/2*hl-dx/2*hh
  · rintro ⟨k,rfl⟩; exact all_signs_period _ hp _ k

theorem nonfull (p : ℕ→ℤ) (b : ℤ) (hb : 2≤b) (a c : ℤ)
    (ha : coeff p 0=2*b*a) (hc : coeff p 1=2*b*c) : ¬Full p := by
  intro h
  have br : (2:ℝ)≤b := by exact_mod_cast hb
  have bp : 0<(b:ℝ) := by linarith
  have fit : fits (enc p (Real.pi/(b:ℝ))) 4 := by
    apply (grid_alias _ _ _ (by decide)).2
    intro r hr; rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
    · refine ⟨a,?_⟩; rw [ha]; push_cast; field_simp
    · refine ⟨c,?_⟩; rw [hc]; push_cast; field_simp
  obtain ⟨k,hk⟩ := (h _).1 fit
  have kpos : 0<(k:ℝ) := by
    have hpos := div_pos Real.pi_pos bp
    rw [hk] at hpos; exact pos_of_mul_pos_left hpos Real.pi_pos.le
  have k1 : (1:ℝ)≤k := by
    have : (0:ℤ)<k := by exact_mod_cast kpos
    exact_mod_cast (show (1:ℤ)≤k by omega)
  have hh := mul_le_mul_of_nonneg_right k1 Real.pi_pos.le
  have sm : Real.pi/(b:ℝ)<Real.pi := by
    apply (div_lt_iff₀ bp).2
    nlinarith [mul_le_mul_of_nonneg_left br Real.pi_pos.le,Real.pi_pos]
  linarith

theorem classify (p : ℕ→ℤ) (hp : binary p) (h1 : p 1=1) :
    Full p ↔ p 3= -1 ∧ p 4= -1 := by
  rcases hp 2 with h2|h2 <;> rcases hp 3 with h3|h3 <;> rcases hp 4 with h4|h4 <;>
    simp only [h3,h4] <;> norm_num
  · apply nonfull p 2 (by decide) 0 0 <;> norm_num [coeff,h1,h2,h3,h4]
  · apply nonfull p 4 (by decide) 0 (-1) <;> norm_num [coeff,h1,h2,h3,h4]
  · apply nonfull p 3 (by decide) (-1) 3 <;> norm_num [coeff,h1,h2,h3,h4]
  · apply gcd_two_full p hp (-2) (-1); norm_num [coeff,h1,h2,h3,h4]
  · apply nonfull p 3 (by decide) 2 (-2) <;> norm_num [coeff,h1,h2,h3,h4]
  · apply nonfull p 2 (by decide) 3 (-5) <;> norm_num [coeff,h1,h2,h3,h4]
  · apply nonfull p 3 (by decide) 1 1 <;> norm_num [coeff,h1,h2,h3,h4]
  · apply gcd_two_full p hp 0 (-1); norm_num [coeff,h1,h2,h3,h4]

theorem first_switch {ρ : ℝ} (h : 0<ρ) (gate : ρ<Real.pi/30) :
    Can true ρ (3*ρ/4) ∧ ¬Can false ρ (3*ρ/4) := by
  constructor
  · apply (exact_small true _ _ h.le (by norm_num; linarith)).2; simp [amp]
  · rw [exact_small false _ _ h.le (by norm_num; linarith)]; simp [amp]; linarith
theorem second_switch {ρ : ℝ} (h : Real.pi/30≤ρ) (gate : ρ<Real.pi/18) :
    Can false ρ (9*ρ/8) ∧ ¬Can true ρ (9*ρ/8) := by
  have hp : 0≤ρ := by linarith [Real.pi_pos]
  constructor
  · apply (exact_small false _ _ hp (by norm_num; linarith)).2; simp [amp]
  · intro hc; have := jump_lower h hc; linarith [Real.pi_pos]
end SwitchLC
