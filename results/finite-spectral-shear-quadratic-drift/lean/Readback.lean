import SignedLC

noncomputable section
open scoped BigOperators
namespace SignedLC
open RetainedLC PhaseLC
variable {A : Type*}

/-- Check the torus selector against the genuine pointwise product of the
    Fourier characters for every representative of the two angular coordinates. -/
def character (k : Mode) (θ : Disp) := cis (dotDisp k θ)

theorem multiplier_on_character (k m : Mode) (θ : Disp) :
    character (-m.1,-m.2) θ * character k θ = character (k.1-m.1,k.2-m.2) θ := by
  simp only [character,← cis_add]
  congr 1
  simp only [dotDisp]; push_cast; ring

theorem shift_selector (k p m : Mode) : (k.1-p.1,k.2-p.2) = m ↔ p = (k.1-m.1,k.2-m.2) := by
  obtain ⟨k₁,k₂⟩ := k; obtain ⟨p₁,p₂⟩ := p; obtain ⟨m₁,m₂⟩ := m
  simp only [Prod.mk.injEq]; omega

theorem arg_cis {p : ℝ} (hp : p ∈ Set.Ioc (-Real.pi) Real.pi) : Complex.arg (cis p) = p := by
  have h1 : -Real.pi < ((p:ℂ)*Complex.I).im := by simpa using hp.1
  have h2 : ((p:ℂ)*Complex.I).im ≤ Real.pi := by simpa using hp.2
  simpa [cis,Complex.log_im] using congrArg Complex.im (Complex.log_exp h1 h2)

def linearRead (z ref : ℂ) (t : ℝ) : ℝ := -(Complex.arg (z/ref))/(2*t)

theorem readout_linear (s : Finset (Basis A)) (ρ : State s) (n : A → ℤ) (rad : A → ℝ)
    (a b d : ℝ) (h : Disp) (c m : Mode) (l : ℤ) (σ t : ℝ) (tne : t ≠ 0) (trans : Disp)
    (J : ℕ) (hj : 0 < J) (W : Mask A)
    (narrow : ∀ x ∈ s, ∀ z ∈ s, |l + (n z.1 - n x.1)| < (J:ℤ))
    (visible : readout s ρ n rad a b d h (0,0) m l σ t trans J W ≠ 0)
    (branch : -(2*t*dotDisp c (row a b d h m l)) ∈ Set.Ioc (-Real.pi) Real.pi) :
    linearRead (readout s ρ n rad a b d h c m l σ t trans J W)
      (readout s ρ n rad a b d h (0,0) m l σ t trans J W) t = dotDisp c (row a b d h m l) := by
  rw [linearRead,phase_ratio s ρ n rad a b d h c m l σ t trans J hj W narrow visible,
      arg_cis branch,neg_neg]
  field_simp

/-- Two unit boost axes in the marked lattice recover both real components.
    Input Z is an actual readout above when readout_linear's checks hold. -/
theorem coordinate_reads (v : Disp) : (dotDisp (1,0) v,dotDisp (0,1) v) = v := by
  simp [dotDisp]

/-- Explicit inverse for h in the same 2D chart. -/
def inverseMetric (a b d : ℝ) (u : Disp) : Disp :=
  ((d*u.1-b*u.2)/(a*d-b^2),(a*u.2-b*u.1)/(a*d-b^2))

theorem inverse_metric_exact (a b d : ℝ) (h : Disp) (hg : a*d-b^2 ≠ 0) :
    inverseMetric a b d (metric a b d h) = h := by
  apply Prod.ext <;> simp only [inverseMetric,metric] <;> apply (div_eq_iff hg).2 <;> ring
end SignedLC
