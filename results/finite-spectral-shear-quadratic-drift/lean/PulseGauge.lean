import PulseRaw
noncomputable section
namespace PulseLC
open PhaseLC RetainedLC SignedLC ClockLC
variable {A : Type*}

def affineAt (o v : Disp) (t : ℝ) : Disp := (o.1+t*v.1,o.2+t*v.2)
def addV (v w : Disp) : Disp := (v.1+w.1,v.2+w.2)
def vel (da db dd : ℝ) (u : Disp) (c : Mode) : Disp :=
  (u.1+2*(metric da db dd (torVec c)).1,u.2+2*(metric da db dd (torVec c)).2)

/-- A quadratic metric displacement whose restriction to the common momentum
support is affine can be compensated by an ordinary spatial origin. -/
theorem single_energy (n : A → ℤ) (rad : A → ℝ) (a b d da db dd C : ℝ) (u : Disp)
    (c : Mode) (σ : ℝ) (x : Basis A)
    (hx : quad da db dd (torVec x.2) = dotDisp x.2 u + C) :
    lcEnergy n rad (a+da) (b+db) (d+dd) (0,0) c σ x =
    lcEnergy n rad a b d (0,0) c σ x + dotDisp x.2 (vel da db dd u c)
        + quad da db dd (torVec c) + C := by
  simp only [lcEnergy,energy,vel,metric,torVec,dotDisp,quad,mul_zero,add_zero] at *
  linear_combination hx

theorem amplitude_comp (s : Finset (Basis A)) (ρ : State s) (n : A → ℤ) (rad : A → ℝ)
    (a b d da db dd C : ℝ) (u O : Disp) (c m : Mode) (t σ : ℝ)
    (support : ∀ x ∈ s, quad da db dd (torVec x.2) = dotDisp x.2 u+C)
    (x : Basis A) (hx : x ∈ s) (z : Basis A) (hz : z ∈ s) :
    amplitude ρ.entry (lcEnergy n rad (a+da) (b+db) (d+dd) (0,0) c σ) t
      (-(affineAt O (vel da db dd u c) t).1,-(affineAt O (vel da db dd u c) t).2) m x z =
    amplitude ρ.entry (lcEnergy n rad a b d (0,0) c σ) t (-O.1,-O.2) m x z := by
  by_cases hm : (x.2.1-z.2.1,x.2.2-z.2.2)=m
  · subst m
    rw [amplitude,amplitude,if_pos rfl,if_pos rfl,single_energy n rad a b d da db dd C u c σ x (support x hx),
      single_energy n rad a b d da db dd C u c σ z (support z hz)]
    congr 2
    simp only [affineAt,dotDisp,Int.cast_sub]
    ring
  · simp [amplitude,hm]

/-- All raw spatial Fourier entries, every angular scan j, arbitrary J/W.
No alias, gain, visibility or quotient assumption is needed for this identity.
Source and detector unchanged; holonomy is zero in both devices. -/
theorem raw_at_correct_origin (s : Finset (Basis A)) (ρ : State s) (n : A → ℤ) (rad : A → ℝ)
    (a b d da db dd C : ℝ) (u O : Disp) (c m : Mode) (t σ γ : ℝ) (W : Mask A) (J j : ℕ)
    (support : ∀ x ∈ s, quad da db dd (torVec x.2) = dotDisp x.2 u+C) :
    rawSample s ρ n rad (a+da) (b+db) (d+dd) (0,0) σ t
      (fun _ => affineAt O (vel da db dd u c) t) (fun _ => γ) W m c J j =
    rawSample s ρ n rad a b d (0,0) σ t (fun _ => O) (fun _ => γ) W m c J j := by
  simp only [rawSample,integral]
  apply Finset.sum_congr rfl; intro x hx
  apply Finset.sum_congr rfl; intro z hz
  rw [amplitude_comp s ρ n rad a b d da db dd C u O c m t σ support x hx z hz]

theorem affine_sum (o v w : Disp) (t : ℝ) :
    affineAt o (addV v w) t = affineAt (affineAt o v t) w t := by
  apply Prod.ext <;> simp only [affineAt,addV] <;> ring

theorem fixed_control_all_times (s : Finset (Basis A)) (ρ : State s) (n : A → ℤ) (rad : A → ℝ)
    (a b d da db dd C : ℝ) (u O v : Disp) (c m : Mode) (t σ γ : ℝ) (W : Mask A) (J j : ℕ)
    (support : ∀ x ∈ s, quad da db dd (torVec x.2) = dotDisp x.2 u+C) :
    rawSample s ρ n rad (a+da) (b+db) (d+dd) (0,0) σ t
      (fun _ => affineAt O (addV v (vel da db dd u c)) t) (fun _ => γ) W m c J j =
    rawSample s ρ n rad a b d (0,0) σ t (fun _ => affineAt O v t) (fun _ => γ) W m c J j := by
  rw [affine_sum]
  exact raw_at_correct_origin s ρ n rad a b d da db dd C u _ c m t σ γ W J j support

theorem affine_interpolant (r t : ℝ) (hr : r ≠ t) (x y : Disp) :
    ∃ O v, affineAt O v r = x ∧ affineAt O v t = y := by
  have h : t-r ≠ 0 := sub_ne_zero.mpr hr.symm
  let v : Disp := ((y.1-x.1)/(t-r),(y.2-x.2)/(t-r))
  refine ⟨(x.1-r*v.1,x.2-r*v.2),v,?_,?_⟩ <;>
   apply Prod.ext <;> simp only [affineAt,v] <;> field_simp <;> ring

/-- One channel may be instructed differently in its two acquisitions. One
affine drift fits *all* Fourier modes and all raw rotations at these times
simultaneously, not a separate fit for each observable. -/
theorem two_frame_full_raw_gauge (s : Finset (Basis A)) (ρ : State s) (n : A → ℤ) (rad : A → ℝ)
    (a b d da db dd C : ℝ) (u O v : Disp) (c₁ c₂ : Mode) (t₁ t₂ : ℝ) (ht : t₁≠t₂)
    (σ γ₁ γ₂ : ℝ) (W : Mask A) (support : ∀ x ∈ s, quad da db dd (torVec x.2) = dotDisp x.2 u+C) :
    ∃ O' v', ∀ (m : Mode) (J j : ℕ),
      rawSample s ρ n rad (a+da) (b+db) (d+dd) (0,0) σ t₁
        (fun _ => affineAt O' v' t₁) (fun _ => γ₁) W m c₁ J j =
      rawSample s ρ n rad a b d (0,0) σ t₁
        (fun _ => affineAt O v t₁) (fun _ => γ₁) W m c₁ J j ∧
      rawSample s ρ n rad (a+da) (b+db) (d+dd) (0,0) σ t₂
        (fun _ => affineAt O' v' t₂) (fun _ => γ₂) W m c₂ J j =
      rawSample s ρ n rad a b d (0,0) σ t₂
        (fun _ => affineAt O v t₂) (fun _ => γ₂) W m c₂ J j := by
  obtain ⟨O',v',h₁,h₂⟩ := affine_interpolant t₁ t₂ ht
      (affineAt (affineAt O v t₁) (vel da db dd u c₁) t₁)
      (affineAt (affineAt O v t₂) (vel da db dd u c₂) t₂)
  refine ⟨O',v',?_⟩; intro m J j
  rw [h₁,h₂]
  exact ⟨raw_at_correct_origin s ρ n rad a b d da db dd C u _ c₁ m t₁ σ γ₁ W J j support,
    raw_at_correct_origin s ρ n rad a b d da db dd C u _ c₂ m t₂ σ γ₂ W J j support⟩

def atoms : Finset Mode := {(0,0),(1,0),(0,1)}

theorem offdiag_witness (δ : ℝ) (p : Mode) (hp : p ∈ atoms) :
    quad 0 δ 0 (torVec p) = dotDisp p (0,0) + 0 := by
  simp only [atoms,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl <;> simp [quad,torVec,dotDisp]

theorem offdiag_zero_control_locked (δ : ℝ) : vel 0 δ 0 (0,0) (0,0) = (0,0) := by
  simp [vel,metric,torVec]

theorem diagonal_witness (δ : ℝ) (p : Mode) (hp : p ∈ atoms) :
    quad δ 0 δ (torVec p) = dotDisp p (δ,δ) + 0 := by
  simp only [atoms,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl <;> simp [quad,torVec,dotDisp]

theorem offdiag_SPD (δ x y : ℝ) (hd : |δ|<1) (hne : (x,y) ≠ (0,0)) :
    0 < quad 1 δ 1 (x,y) := by
  have hu := (abs_lt.mp hd).2
  have hl := (abs_lt.mp hd).1
  have hn : 0 < x^2 + y^2 := by
    by_cases xx : x=0
    · subst x
      have yy : y≠0 := by intro h; subst y; exact hne rfl
      simpa using sq_pos_of_ne_zero yy
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero xx) (sq_nonneg y)
  unfold quad
  by_cases hh : 0 ≤ x*y
  · by_cases h0 : x*y = 0
    · nlinarith only [h0,hn,mul_eq_zero_of_left h0 δ]
    · have hp := mul_pos (show 0<1+δ by linarith) (lt_of_le_of_ne hh (Ne.symm h0))
      nlinarith only [sq_nonneg (x-y),hp]
  · have hp := mul_pos (show 0<1-δ by linarith) (show 0 < -(x*y) by linarith)
    nlinarith only [sq_nonneg (x+y),hp]
end PulseLC
