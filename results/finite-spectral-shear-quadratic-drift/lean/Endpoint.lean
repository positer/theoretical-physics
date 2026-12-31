import Readback
noncomputable section
open scoped BigOperators
namespace SignedLC
open RetainedLC PhaseLC
variable {A : Type*}

abbrev Table := Mode → ℤ → Mode → ℂ
def axes : Finset Mode := {(1,0),(0,1)}
def pairRead (Z : Table) (t : ℝ) (m : Mode) (l : ℤ) : Disp :=
  (linearRead (Z m l (1,0)) (Z m l (0,0)) t,
   linearRead (Z m l (0,1)) (Z m l (0,0)) t)
def decode (Z : Table) (t : ℝ) (k : ℤ) : ℝ × ℝ × ℝ × Disp :=
  let X := mid (pairRead Z t (1,0) k) (pairRead Z t (1,0) (-k))
  let Y := mid (pairRead Z t (0,1) k) (pairRead Z t (0,1) (-k))
  let u := diff k (pairRead Z t (1,0) k) (pairRead Z t (1,0) (-k))
  (X.1,X.2,Y.2,inverseMetric X.1 X.2 Y.2 u)

def readings (s : Finset (Basis A)) (ρ : State s) (n : A → ℤ) (rad : A → ℝ)
    (a b d : ℝ) (h : Disp) (σ t : ℝ) (trans : Disp) (J : ℕ) (W : Mask A) : Table :=
  fun m l c => readout s ρ n rad a b d h c m l σ t trans J W

/-- Full noiseless finite-data implication with explicit branch/visibility checks.
    No hypotheses directly on decoded rows or on factorization of a measured phase. -/
theorem finite_signed_decoder (s : Finset (Basis A)) (ρ : State s) (n : A → ℤ) (rad : A → ℝ)
    (a b d : ℝ) (h : Disp) (σ t : ℝ) (trans : Disp) (J : ℕ) (W : Mask A) (k : ℤ)
    (hj : 0 < J) (hk : k ≠ 0) (tne : t ≠ 0) (hg : a*d-b^2 ≠ 0)
    (narrow : ∀ l ∈ ({k,-k}:Finset ℤ), ∀ x ∈ s, ∀ z ∈ s, |l+(n z.1-n x.1)| < (J:ℤ))
    (visible : ∀ m ∈ axes, ∀ l ∈ ({k,-k}:Finset ℤ),
      readings s ρ n rad a b d h σ t trans J W m l (0,0) ≠ 0)
    (branch : ∀ m ∈ axes, ∀ l ∈ ({k,-k}:Finset ℤ), ∀ c ∈ axes,
      -(2*t*dotDisp c (row a b d h m l)) ∈ Set.Ioc (-Real.pi) Real.pi) :
    decode (readings s ρ n rad a b d h σ t trans J W) t k = (a,b,d,h) := by
  have X : (1,0) ∈ axes := by simp [axes]
  have Y : (0,1) ∈ axes := by simp [axes]
  have E (m : Mode) (hm : m ∈ axes) (l : ℤ) (hl : l ∈ ({k,-k}:Finset ℤ)) :
      pairRead (readings s ρ n rad a b d h σ t trans J W) t m l = row a b d h m l := by
    simp only [pairRead,readings]
    rw [readout_linear s ρ n rad a b d h (1,0) m l σ t tne trans J hj W
      (narrow l hl) (visible m hm l hl) (branch m hm l hl _ X)]
    rw [readout_linear s ρ n rad a b d h (0,1) m l σ t tne trans J hj W
      (narrow l hl) (visible m hm l hl) (branch m hm l hl _ Y)]
    exact coordinate_reads _
  simp only [decode,E _ X k (by simp),E _ X (-k) (by simp),E _ Y k (by simp),E _ Y (-k) (by simp),
    mid_recovers_column,(metric_axes a b d).1,(metric_axes a b d).2,
    diff_recovers_holonomy_image a b d h (1,0) k hk, inverse_metric_exact a b d h hg]
end SignedLC
