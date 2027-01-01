import ThreePointExact
import TwoReadGap
noncomputable section
open Set SACQHardware SACQTwoRead SACQTwoRead.ZLocal SACQTwoRead.ZLocal.Menu SACQTwoRead.FiniteNoise
open FiniteMenuPhase.ThreePointBridge FiniteMenuPhase.ThreePoint
namespace ExplicitTwoGap

/-- Abstract three-chord certificate, still over the original interval-bounded hardware and its
true physical minimax. Each probe can separate at most one of three witness pairs. -/
theorem three_chord_lower {ε R : ℝ} (hε : 0 ≤ ε) (x y H : Fin 3 → ℝ)
    (valid : ∀ i, 0 ≤ H i ∧ H i ≤ edge (x i) ∧ H i * y i ≤ ε ∧ R < chord (x i) (H i))
    (sep : ∀ p : Probe, ∀ i j, i ≠ j → y i < |slope p (x i)| → y j < |slope p (x j)| → False)
    (P : Fin 2 → Probe) : R < minimax P ε := by
  classical
  by_contra! better
  have separated (i : Fin 3) : ∃ j : Fin 2, y i < |slope (P j) (x i)| := by
    by_contra! no
    obtain ⟨h0,dom,obs,radius⟩ := valid i
    exact (not_lt_of_ge better) (true_witness P hε h0 dom
      (fun j => (mul_le_mul_of_nonneg_left (no j) h0).trans obs) radius)
  choose f hf using separated
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    have hi := hf i
    rw [eq] at hi
    exact sep (P (f j)) i j ne hi (hf j)
  have card := Fintype.card_le_of_injective f inj
  norm_num at card

-- Values in this file are exact rationals; no floating-point approximation enters the proof.
abbrev x0 : ℝ := -(11586109257383/400000000000000)
abbrev x1 : ℝ := 3949560751333/31250000000000
abbrev x2 : ℝ := 336492020538579/2500000000000000
abbrev y0 : ℝ := 4578093799456242966846196471/5000000000000000000000000000
abbrev y1 : ℝ := 2127691961676503657164072357/2000000000000000000000000000
abbrev y2 : ℝ := 10727811153017605193275561263/10000000000000000000000000000
abbrev xs : Fin 3 → ℝ := ![x0,x1,x2]
abbrev ys : Fin 3 → ℝ := ![y0,y1,y2]
abbrev halfWidths (i : Fin 3) : ℝ := e/(ys i)

theorem radii : ∀ i, 0 ≤ halfWidths i ∧ halfWidths i ≤ edge (xs i) ∧
     halfWidths i * ys i ≤ e ∧ r+371954/10^14 < chord (xs i) (halfWidths i) := by
  intro i; fin_cases i <;> norm_num [halfWidths,xs,ys,x0,x1,x2,y0,y1,y2,e,r,edge,chord]

set_option maxHeartbeats 2000000 in
theorem pairwise_separation (p : Probe) (i j : Fin 3) (ne : i ≠ j)
    (hi : ys i < |slope p (xs i)|) (hj : ys j < |slope p (xs j)|) : False := by
  have g (u : ℝ) (u0 : 0 ≤ u) (u1 : u ≤ 2/5) := abs_le.mp (abs_slope_le u0 u1 p)
  obtain ⟨a0,b0⟩ := g 0 (by norm_num) (by norm_num)
  obtain ⟨a1,b1⟩ := g (2/5) (by norm_num) (by norm_num)
  obtain ⟨a2,b2⟩ := g (22526652284555/100000000000000) (by norm_num) (by norm_num)
  obtain ⟨a3,b3⟩ := g (22667/100000) (by norm_num) (by norm_num)
  obtain ⟨a4,b4⟩ := g (25262034058327/100000000000000) (by norm_num) (by norm_num)
  norm_num [slope,T,D] at a0 b0 a1 b1 a2 b2 a3 b3 a4 b4
  fin_cases i <;> fin_cases j <;> try (exfalso; exact ne rfl)
  all_goals
    rcases lt_abs.mp hi with hi|hi <;> rcases lt_abs.mp hj with hj|hj <;>
      norm_num [xs,ys,x0,x1,x2,y0,y1,y2,slope] at hi hj <;>
      linarith only [hi,hj,a0,b0,a1,b1,a2,b2,a3,b3,a4,b4]

theorem physical_two_gap (P : Fin 2 → Probe) :
    minimax (id : Probe → Probe) e + 371954/10^14 < minimax P e := by
  rw [exact_all]
  exact three_chord_lower (by norm_num [e]) xs ys halfWidths radii pairwise_separation P

/-- The universal margin is also strict at the minimizing pair, not just a lower bound
for every tuple individually. -/
theorem attained_gap : ∃ (P : Fin 2 → Probe) (δ : ℝ),
    371954/10^14 < δ ∧ minimax P e = minimax (id : Probe → Probe) e + δ ∧
    ∀ Q : Fin 2 → Probe, minimax (id : Probe → Probe) e + δ ≤ minimax Q e := by
  obtain ⟨P,hP⟩ := FixedMenuGap.optimum_attained (show 0 < e by norm_num [e])
  refine ⟨P,minimax P e - minimax (id : Probe → Probe) e,?_,by ring,?_⟩
  · linarith only [physical_two_gap P]
  · intro Q; linarith only [hP Q]

end ExplicitTwoGap
