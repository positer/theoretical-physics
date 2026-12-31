import Endpoint

noncomputable section
namespace ClockLC
open RetainedLC PhaseLC SignedLC
variable {A : Type*}

/-- D(γ) W D(−γ) at the detector, before carrying out the DFT. -/
def reorigin (n : A → ℤ) (γ : ℝ) (W : Mask A) : Mask A :=
  fun y x => cis (((n y:ℝ)-(n x:ℝ))*γ) * W y x

/-- The torus Fourier sign in amplitude is minus, so the new origin
    d is supplied as the physical displacement −d. -/
def physical (s : Finset (Basis A)) (ρ : State s) (n : A → ℤ) (rad : A → ℝ)
    (a b d : ℝ) (h : Disp) (σ : ℝ) (J : ℕ) (W : Mask A)
    (origin : Mode → Disp) (angle : Mode → ℝ) (gain : Table) (t : ℝ) : Table :=
  fun m l c => gain m l c * readout s ρ n rad a b d h c m l σ t
    (-(origin c).1,-(origin c).2) J (reorigin n (angle c) W)

def base (s : Finset (Basis A)) (ρ : State s) (n : A → ℤ) (rad : A → ℝ)
    (a b d : ℝ) (h : Disp) (σ : ℝ) (J : ℕ) (W : Mask A) (t : ℝ) (m : Mode) (l : ℤ) :=
  readout s ρ n rad a b d h (0,0) m l σ t (0,0) J W

def calibration (origin : Mode → Disp) (angle : Mode → ℝ) (gain : Table) : Table :=
  fun m l c => gain m l c * cis (dotDisp m (origin c) - (l:ℝ)*angle c)

theorem entry_origin (R : Kernel A) (E : Basis A → ℝ) (n : A → ℤ) (W : Mask A)
    (t : ℝ) (m : Mode) (l : ℤ) (δ : Disp) (γ : ℝ) (x z : Basis A) :
    amplitude R E t (-δ.1,-δ.2) m x z * exactMask l n (reorigin n γ W) z.1 x.1 =
      (amplitude R E t (0,0) m x z * exactMask l n W z.1 x.1) *
        cis (dotDisp m δ - (l:ℝ)*γ) := by
  by_cases hm : (x.2.1-z.2.1,x.2.2-z.2.2) = m
  · by_cases hl : n x.1 - n z.1 = l
    · subst l
      simp only [amplitude,hm,ite_true,exactMask,reorigin,dot_neg,sub_neg_eq_add,Int.cast_sub]
      have h0 : dotDisp m (0,0) = 0 := by simp [dotDisp]
      rw [h0,sub_zero]
      rw [show dotDisp m δ - ((n x.1:ℝ)-(n z.1:ℝ))*γ =
            dotDisp m δ + ((n z.1:ℝ)-(n x.1:ℝ))*γ by ring]
      rw [cis_add,cis_add]
      ring
    · simp [exactMask,hl]
  · simp [amplitude,hm]

theorem readout_origin (s : Finset (Basis A)) (ρ : State s) (n : A → ℤ) (rad : A → ℝ)
    (a b d : ℝ) (h : Disp) (c m : Mode) (l : ℤ) (σ t : ℝ) (δ : Disp) (γ : ℝ)
    (J : ℕ) (hj : 0 < J) (W : Mask A)
    (narrow : ∀ x ∈ s, ∀ z ∈ s, |l+(n z.1-n x.1)| < (J:ℤ)) :
    readout s ρ n rad a b d h c m l σ t (-δ.1,-δ.2) J (reorigin n γ W) =
      readout s ρ n rad a b d h c m l σ t (0,0) J W *
        cis (dotDisp m δ - (l:ℝ)*γ) := by
  simp only [readout, unaliased s _ J hj l n _ narrow, integral, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x hx
  apply Finset.sum_congr rfl; intro z hz
  exact entry_origin _ _ n W t m l δ γ x z

theorem physical_cov (s : Finset (Basis A)) (ρ : State s) (n : A → ℤ) (rad : A → ℝ)
    (a b d : ℝ) (h : Disp) (σ : ℝ) (J : ℕ) (hj : 0 < J) (W : Mask A)
    (origin : Mode → Disp) (angle : Mode → ℝ) (gain : Table)
    (t : ℝ) (m : Mode) (l : ℤ) (c : Mode)
    (narrow : ∀ x ∈ s, ∀ z ∈ s, |l+(n z.1-n x.1)| < (J:ℤ)) :
    physical s ρ n rad a b d h σ J W origin angle gain t m l c =
      base s ρ n rad a b d h σ J W t m l * calibration origin angle gain m l c *
      cis (-(2*t*dotDisp c (row a b d h m l))) := by
  rw [physical,readout_origin s ρ n rad a b d h c m l σ t (origin c) (angle c) J hj W narrow,
      readout_cov s ρ n rad a b d h c m l σ t (0,0) J hj W narrow]
  unfold base calibration
  ring

def four (Z : ℝ → Table) (t₁ t₂ : ℝ) (m : Mode) (l : ℤ) (c : Mode) :=
  Z t₂ m l c * Z t₁ m l (0,0) / (Z t₁ m l c * Z t₂ m l (0,0))

theorem pure_four (v₁ v₂ g g₀ : ℂ) (t₁ t₂ r : ℝ)
    (h₁ : v₁ ≠ 0) (h₂ : v₂ ≠ 0) (hg : g ≠ 0) (hz : g₀ ≠ 0) :
    ((v₂*g*cis (-(2*t₂*r)))*(v₁*g₀)) /
    ((v₁*g*cis (-(2*t₁*r)))*(v₂*g₀)) = cis (-(2*(t₂-t₁)*r)) := by
  apply (div_eq_iff (by simp [h₁,h₂,hg,hz])).2
  have hh : cis (-(2*(t₂-t₁)*r))*cis (-(2*t₁*r)) = cis (-(2*t₂*r)) := by
    rw [← cis_add]; congr 1; ring
  rw [← hh]; ring

theorem physical_four (s : Finset (Basis A)) (ρ : State s) (n : A → ℤ) (rad : A → ℝ)
    (a b d : ℝ) (h : Disp) (σ : ℝ) (J : ℕ) (hj : 0 < J) (W : Mask A)
    (origin : Mode → Disp) (angle : Mode → ℝ) (gain : Table)
    (t₁ t₂ : ℝ) (m : Mode) (l : ℤ) (c : Mode)
    (narrow : ∀ x ∈ s, ∀ z ∈ s, |l+(n z.1-n x.1)| < (J:ℤ))
    (h₁ : base s ρ n rad a b d h σ J W t₁ m l ≠ 0)
    (h₂ : base s ρ n rad a b d h σ J W t₂ m l ≠ 0)
    (hg : gain m l c ≠ 0) (hz : gain m l (0,0) ≠ 0) :
    four (physical s ρ n rad a b d h σ J W origin angle gain) t₁ t₂ m l c =
    cis (-(2*(t₂-t₁)*dotDisp c (row a b d h m l))) := by
  simp only [four,physical_cov s ρ n rad a b d h σ J hj W origin angle gain _ m l _ narrow]
  have hr : dotDisp (0,0) (row a b d h m l) = 0 := by simp [dotDisp]
  simp only [hr,mul_zero,neg_zero,show cis 0 = 1 by simp [cis],mul_one]
  exact pure_four _ _ _ _ _ _ _ h₁ h₂ (by simp [calibration,hg]) (by simp [calibration,hz])
end ClockLC
