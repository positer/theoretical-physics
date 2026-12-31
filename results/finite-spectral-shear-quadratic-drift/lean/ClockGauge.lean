import ClockEndpoint

noncomputable section
namespace ClockLC
open RetainedLC PhaseLC SignedLC
variable {A : Type*}

theorem star_cis (r : ℝ) : star (cis r) = cis (-r) := by
  apply mul_left_cancel₀ (cis_ne r)
  calc
    cis r * star (cis r) = 1 := by simp only [Complex.star_def,Complex.mul_conj',cis_norm,one_pow,Complex.ofReal_one]
    _ = cis r * cis (-r) := (cis_mul_neg r).symm

/-- Actual unitary conjugation of an arbitrary finite physical source, not
    independent rephasing of observed entries at each boost. -/
def diagState (s : Finset (Basis A)) (ρ : State s) (φ : Basis A → ℝ) : State s where
  entry x y := cis (φ x) * ρ.entry x y * star (cis (φ y))
  herm x hx y hy := by
    rw [ρ.herm x hx y hy]
    simp only [star_mul,star_star]; ring
  trace_one := by
    convert ρ.trace_one using 1
    apply Finset.sum_congr rfl; intro x hx
    rw [star_cis]
    calc cis (φ x) * ρ.entry x x * cis (-φ x) = ρ.entry x x * (cis (φ x)*cis (-φ x)) := by ring
         _ = _ := by rw [cis_mul_neg,mul_one]
  positive f := by
    let g := fun x => star (cis (φ x)) * f x
    have H := ρ.positive g
    convert H using 1
    congr 1
    apply Finset.sum_congr rfl; intro x hx
    apply Finset.sum_congr rfl; intro y hy
    dsimp only [g]; simp only [star_mul,star_star]; ring

def retime (t : ℝ) (E E' : Basis A → ℝ) : Basis A → ℝ :=
  fun x => t * (E' x - E x)

theorem compensated_amplitude (s : Finset (Basis A)) (ρ : State s) (E E' : Basis A → ℝ)
    (t : ℝ) (m : Mode) (x z : Basis A) :
    amplitude (diagState s ρ (retime t E E')).entry E' t (0,0) m x z =
    amplitude ρ.entry E t (0,0) m x z := by
  by_cases hm : (x.2.1-z.2.1,x.2.2-z.2.2)=m
  · simp only [amplitude,hm,ite_true,diagState,retime,star_cis]
    calc
      _ = ρ.entry x z * (cis (t*(E' x-E x)) * cis (-(t*(E' z-E z))) *
        cis (-(t*(E' x-E' z))-dotDisp m (0,0))) := by ring
      _ = _ := by rw [← cis_add,← cis_add]; congr 2; ring
  · simp [amplitude,hm]

theorem compensated_base (s : Finset (Basis A)) (ρ : State s) (n : A → ℤ) (rad : A → ℝ)
    (a b d a' b' d' : ℝ) (h h' : Disp) (σ t : ℝ) (J : ℕ) (W : Mask A) (m : Mode) (l : ℤ) :
    base s (diagState s ρ (retime t (lcEnergy n rad a b d h (0,0) σ)
          (lcEnergy n rad a' b' d' h' (0,0) σ))) n rad a' b' d' h' σ J W t m l =
    base s ρ n rad a b d h σ J W t m l := by
  have H : amplitude (diagState s ρ (retime t (lcEnergy n rad a b d h (0,0) σ)
          (lcEnergy n rad a' b' d' h' (0,0) σ))).entry
          (lcEnergy n rad a' b' d' h' (0,0) σ) t (0,0) m =
         amplitude ρ.entry (lcEnergy n rad a b d h (0,0) σ) t (0,0) m := by
    funext x z
    apply compensated_amplitude
  unfold base readout
  rw [H]

/-- A symmetric metric displacement paired with m can be traded for the m-part
    of the boost phase. Marked coordinates, no rectangular-torus approximation. -/
def originGauge (a b d a' b' d' t : ℝ) (D : Mode → Disp) (c : Mode) : Disp :=
  let v := metric (a'-a) (b'-b) (d'-d) (torVec c)
  ((D c).1+2*t*v.1,(D c).2+2*t*v.2)
def angleGauge (a b d a' b' d' : ℝ) (h h' : Disp) (t : ℝ) (γ : Mode → ℝ) (c : Mode) :=
  γ c + 2*t*(dotDisp c (metric a' b' d' h')-dotDisp c (metric a b d h))

theorem gauge_angle_identity (a b d a' b' d' : ℝ) (h h' : Disp) (t : ℝ)
    (D : Mode → Disp) (γ : Mode → ℝ) (m : Mode) (l : ℤ) (c : Mode) :
    (dotDisp m (originGauge a b d a' b' d' t D c) - (l:ℝ)*angleGauge a b d a' b' d' h h' t γ c)
    + (-(2*t*dotDisp c (row a' b' d' h' m l))) =
    (dotDisp m (D c) - (l:ℝ)*γ c) + (-(2*t*dotDisp c (row a b d h m l))) := by
  simp only [originGauge,angleGauge,row,metric,torVec,dotDisp]; ring

/-- At one clock, ONE physical alternative density matrix, independent of m,l,c,
    W and J, together with ONE pair of ordinary origins per boost, reproduces
    all visible or dark unaliased signed records. No free complex gains needed
    (the same gains may be taken identically one). -/
theorem one_clock_gauge (s : Finset (Basis A)) (ρ : State s) (n : A → ℤ) (rad : A → ℝ)
    (a b d a' b' d' : ℝ) (h h' : Disp) (σ t : ℝ) (J : ℕ) (hj : 0 < J) (W : Mask A)
    (D : Mode → Disp) (γ : Mode → ℝ) (gain : Table) (m : Mode) (l : ℤ) (c : Mode)
    (narrow : ∀ x ∈ s, ∀ z ∈ s, |l+(n z.1-n x.1)| < (J:ℤ)) :
    physical s (diagState s ρ (retime t (lcEnergy n rad a b d h (0,0) σ)
        (lcEnergy n rad a' b' d' h' (0,0) σ))) n rad a' b' d' h' σ J W
        (originGauge a b d a' b' d' t D) (angleGauge a b d a' b' d' h h' t γ) gain t m l c =
    physical s ρ n rad a b d h σ J W D γ gain t m l c := by
  rw [physical_cov s _ n rad a' b' d' h' σ J hj W _ _ gain t m l c narrow,
      physical_cov s ρ n rad a b d h σ J hj W D γ gain t m l c narrow,
      compensated_base]
  simp only [calibration,mul_assoc,← cis_add]
  rw [show (dotDisp m (originGauge a b d a' b' d' t D c) - (l:ℝ)*angleGauge a b d a' b' d' h h' t γ c)
    + (-(2*(t*dotDisp c (row a' b' d' h' m l)))) =
    (dotDisp m (D c) - (l:ℝ)*γ c) + (-(2*(t*dotDisp c (row a b d h m l)))) by
    simpa only [mul_assoc] using gauge_angle_identity a b d a' b' d' h h' t D γ m l c]
end ClockLC
