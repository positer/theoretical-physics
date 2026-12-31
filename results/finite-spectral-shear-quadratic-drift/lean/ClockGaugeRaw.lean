import ClockGauge
noncomputable section
namespace ClockLC
open RetainedLC PhaseLC SignedLC
variable {A : Type*}

theorem raw_entry_gauge (s : Finset (Basis A)) (ρ : State s) (n : A → ℤ) (rad : A → ℝ)
    (a b d a' b' d' : ℝ) (h h' : Disp) (σ t : ℝ) (D : Mode → Disp)
    (γ : Mode → ℝ) (W : Mask A) (m c : Mode) (x z : Basis A) :
    amplitude (diagState s ρ (retime t (lcEnergy n rad a b d h (0,0) σ)
      (lcEnergy n rad a' b' d' h' (0,0) σ))).entry (lcEnergy n rad a' b' d' h' c σ) t
      (-(originGauge a b d a' b' d' t D c).1,-(originGauge a b d a' b' d' t D c).2) m x z *
      reorigin n (angleGauge a b d a' b' d' h h' t γ c) W z.1 x.1 =
    amplitude ρ.entry (lcEnergy n rad a b d h c σ) t (-(D c).1,-(D c).2) m x z *
      reorigin n (γ c) W z.1 x.1 := by
  by_cases hm : (x.2.1-z.2.1,x.2.2-z.2.2)=m
  · let E := lcEnergy n rad a b d h (0,0) σ
    let E' := lcEnergy n rad a' b' d' h' (0,0) σ
    let F := lcEnergy n rad a b d h c σ
    let F' := lcEnergy n rad a' b' d' h' c σ
    let φ := retime t E E'
    let D' := originGauge a b d a' b' d' t D c
    let γ' := angleGauge a b d a' b' d' h h' t γ c
    let ν : ℝ := (n z.1:ℝ) - (n x.1:ℝ)
    have H : (φ x + -(φ z) + (-(t*(F' x-F' z))+dotDisp m D') + ν*γ') =
             (-(t*(F x-F z))+dotDisp m (D c)) + ν*(γ c) := by
      have H₁ : F x-F z = E x-E z + 2*dotDisp c (row a b d h m (n x.1-n z.1)) :=
        energy_delta n rad a b d h c m _ σ x z hm rfl
      have H₂ : F' x-F' z = E' x-E' z + 2*dotDisp c (row a' b' d' h' m (n x.1-n z.1)) :=
        energy_delta n rad a' b' d' h' c m _ σ x z hm rfl
      have H₃ := gauge_angle_identity a b d a' b' d' h h' t D γ m (n x.1-n z.1) c
      change dotDisp m D' - ((n x.1-n z.1:ℤ):ℝ)*γ' + _ =
        dotDisp m (D c) - ((n x.1-n z.1:ℤ):ℝ)*(γ c) + _ at H₃
      rw [Int.cast_sub] at H₃
      simp only [φ,retime,ν,H₁,H₂]
      linarith only [H₃]
    simp only [amplitude,hm,ite_true,diagState,reorigin,dot_neg,sub_neg_eq_add,star_cis]
    change (cis (φ x) * ρ.entry x z * cis (-(φ z)) *
        cis (-(t*(F' x-F' z))+dotDisp m D')) * (cis (ν*γ') * W z.1 x.1) =
      (ρ.entry x z * cis (-(t*(F x-F z))+dotDisp m (D c))) * (cis (ν*(γ c))*W z.1 x.1)
    calc
      _ = (ρ.entry x z * W z.1 x.1) *
        (((cis (φ x)*cis (-(φ z)))*cis (-(t*(F' x-F' z))+dotDisp m D'))*cis (ν*γ')) := by ring
      _ = (ρ.entry x z * W z.1 x.1) *
            cis ((-(t*(F x-F z))+dotDisp m (D c)) + ν*(γ c)) := by
        rw [← cis_add,← cis_add,← cis_add,H]
      _ = _ := by rw [cis_add]; ring
  · simp [amplitude,hm]

theorem commute_mask_rot (J j : ℕ) (n : A → ℤ) (W : Mask A) (γ : ℝ) :
    rotated J j n (reorigin n γ W) = reorigin n γ (rotated J j n W) := by
  funext x z; simp only [rotated,reorigin]; ring

/-- Entire finite complex spatial Fourier raw record at each actual sampled
    angular orientation; no DFT extraction, visibility or alias constraint. -/
def rawSample (s : Finset (Basis A)) (ρ : State s) (n : A → ℤ) (rad : A → ℝ)
    (a b d : ℝ) (h : Disp) (σ t : ℝ) (D : Mode → Disp) (γ : Mode → ℝ)
    (W : Mask A) (m c : Mode) (J j : ℕ) :=
  integral s (amplitude ρ.entry (lcEnergy n rad a b d h c σ) t (-(D c).1,-(D c).2) m)
    (rotated J j n (reorigin n (γ c) W))

theorem full_raw_one_clock_gauge (s : Finset (Basis A)) (ρ : State s)
    (n : A → ℤ) (rad : A → ℝ) (a b d a' b' d' : ℝ) (h h' : Disp) (σ t : ℝ)
    (D : Mode → Disp) (γ : Mode → ℝ) (W : Mask A) (m c : Mode) (J j : ℕ) :
    rawSample s (diagState s ρ (retime t (lcEnergy n rad a b d h (0,0) σ)
      (lcEnergy n rad a' b' d' h' (0,0) σ))) n rad a' b' d' h' σ t
      (originGauge a b d a' b' d' t D) (angleGauge a b d a' b' d' h h' t γ) W m c J j =
    rawSample s ρ n rad a b d h σ t D γ W m c J j := by
  simp only [rawSample,commute_mask_rot J j n W,integral]
  apply Finset.sum_congr rfl; intro x hx
  apply Finset.sum_congr rfl; intro z hz
  exact raw_entry_gauge s ρ n rad a b d a' b' d' h h' σ t D γ _ m c x z
end ClockLC
