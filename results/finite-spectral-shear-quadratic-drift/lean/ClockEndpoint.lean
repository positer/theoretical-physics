import ClockOrigins

noncomputable section
namespace ClockLC
open RetainedLC PhaseLC SignedLC
variable {A : Type*}

def boost (p : ℤ) (c : Mode) : Mode := (p*c.1,p*c.2)

theorem dot_boost (p : ℤ) (c : Mode) (v : Disp) :
    dotDisp (boost p c) v = (p:ℝ)*dotDisp c v := by
  simp only [boost,dotDisp,Int.cast_mul]; ring

def clockRead (Z : ℝ → Table) (t₁ t₂ : ℝ) (m : Mode) (l : ℤ) (p : ℤ) (c : Mode) :=
  -Complex.arg (four Z t₁ t₂ m l (boost p c)) / (2*(t₂-t₁)*(p:ℝ))

def clockRow (Z : ℝ → Table) (t₁ t₂ : ℝ) (m : Mode) (l : ℤ) (p : ℤ) : Disp :=
  (clockRead Z t₁ t₂ m l p (1,0),clockRead Z t₁ t₂ m l p (0,1))

def clockDecode (Z : ℝ → Table) (t₁ t₂ : ℝ) (k p : ℤ) :=
  let X := mid (clockRow Z t₁ t₂ (1,0) k p) (clockRow Z t₁ t₂ (1,0) (-k) p)
  let Y := mid (clockRow Z t₁ t₂ (0,1) k p) (clockRow Z t₁ t₂ (0,1) (-k) p)
  let u := diff k (clockRow Z t₁ t₂ (1,0) k p) (clockRow Z t₁ t₂ (1,0) (-k) p)
  (X.1,X.2,Y.2,inverseMetric X.1 X.2 Y.2 u)

/-- Finite spectral source and genuine angular DFT. Calibration and gains vary
    across controls but their arguments do not include time. No nonzero lower
    bound or noise estimate in this exact theorem. -/
theorem two_clock_signed_decoder
    (s : Finset (Basis A)) (ρ : State s) (n : A → ℤ) (rad : A → ℝ)
    (a b d : ℝ) (h : Disp) (σ : ℝ) (J : ℕ) (hj : 0 < J) (W : Mask A)
    (origin : Mode → Disp) (angle : Mode → ℝ) (gain : Table)
    (t₁ t₂ : ℝ) (ht : t₁ < t₂) (k p : ℤ) (hk : k ≠ 0) (hp : 0 < p)
    (hg : a*d-b^2 ≠ 0)
    (narrow : ∀ l ∈ ({k,-k}:Finset ℤ), ∀ x ∈ s, ∀ z ∈ s, |l+(n z.1-n x.1)| < (J:ℤ))
    (visible : ∀ m ∈ axes, ∀ l ∈ ({k,-k}:Finset ℤ),
        base s ρ n rad a b d h σ J W t₁ m l ≠ 0 ∧ base s ρ n rad a b d h σ J W t₂ m l ≠ 0)
    (gains : ∀ m ∈ axes, ∀ l ∈ ({k,-k}:Finset ℤ),
       gain m l (0,0) ≠ 0 ∧ ∀ c ∈ axes, gain m l (boost p c) ≠ 0)
    (branch : ∀ m ∈ axes, ∀ l ∈ ({k,-k}:Finset ℤ), ∀ c ∈ axes,
       -(2*(t₂-t₁)*dotDisp (boost p c) (row a b d h m l)) ∈ Set.Ioc (-Real.pi) Real.pi) :
    clockDecode (physical s ρ n rad a b d h σ J W origin angle gain) t₁ t₂ k p =
    (a,b,d,h) := by
  let Z := physical s ρ n rad a b d h σ J W origin angle gain
  change clockDecode Z t₁ t₂ k p = _
  have X : (1,0) ∈ axes := by simp [axes]
  have Y : (0,1) ∈ axes := by simp [axes]
  have hpR : (p:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hp)
  have htR : t₂-t₁ ≠ 0 := ne_of_gt (sub_pos.mpr ht)
  have E (m : Mode) (hm : m ∈ axes) (l : ℤ) (hl : l ∈ ({k,-k}:Finset ℤ))
      (c : Mode) (hc : c ∈ axes) : clockRead Z t₁ t₂ m l p c = dotDisp c (row a b d h m l) := by
    dsimp only [clockRead,Z]
    rw [physical_four s ρ n rad a b d h σ J hj W origin angle gain t₁ t₂ m l (boost p c)
       (narrow l hl) (visible m hm l hl).1 (visible m hm l hl).2 ((gains m hm l hl).2 c hc)
       (gains m hm l hl).1, arg_cis (branch m hm l hl c hc),neg_neg,dot_boost]
    field_simp
  have R (m : Mode) (hm : m ∈ axes) (l : ℤ) (hl : l ∈ ({k,-k}:Finset ℤ)) :
      clockRow Z t₁ t₂ m l p = row a b d h m l := by
    rw [clockRow,E m hm l hl _ X,E m hm l hl _ Y,coordinate_reads]
  simp only [clockDecode,R _ X k (by simp),R _ X (-k) (by simp),R _ Y k (by simp),
    R _ Y (-k) (by simp),mid_recovers_column,(metric_axes a b d).1,(metric_axes a b d).2,
    diff_recovers_holonomy_image a b d h (1,0) k hk,inverse_metric_exact a b d h hg]
end ClockLC
