import Det
namespace CalLaw
open M0031 UniformTag
noncomputable section
abbrev C (m : ℕ) := Word Bool m
abbrev F (m : ℕ) := C m → W 3 → ℝ
def admissible {m : ℕ} (f : F m) := ∀ c, valid (f c)
def calE (m : ℕ) (l : ℝ) := E (flag (l/2)) m
def jointP (m : ℕ) (l : ℝ) (f : F m) := calE m l (fun c=>E (law P 3 l) 3 (f c))
def jointQ (m : ℕ) (l : ℝ) (f : F m) := calE m l (fun c=>E (law Q 3 l) 3 (f c))
def jreg (m : ℕ) (l : ℝ) (f : F m) := TV 3 l - (jointP m l f - jointQ m l f)
def zeroW : (m : ℕ) → C m
| 0 => ()
| m+1 => (false,zeroW m)
def u (m : ℕ) := ((5:ℝ)/6)^m
def q0 (m : ℕ) := 31*u m/(13+31*u m)
def K (m : ℕ) := 13*q0 m/248832
theorem factor (m : ℕ) (l : ℝ) (f : F (m+1)) :
    jreg (m+1) l f = (1-l/2)*jreg m l (fun c=>f (false,c)) + l/2*jreg m l (fun c=>f (true,c)) := by
  simp only [jreg,jointP,jointQ,calE,E,mean,Fintype.sum_bool,flag,Bool.false_eq_true,ite_false,ite_true]
  ring
theorem base (l : ℝ) (f : F 0) : jreg 0 l f = regret 3 l (f ()) := rfl
theorem numbers (m : ℕ) : 0 < u m ∧ 0 < 13+31*u m ∧ 0 ≤ q0 m ∧ q0 m ≤ 1 := by
  have h : 0<u m := by unfold u; positivity
  have k : 0<13+31*u m := by linarith
  exact ⟨h,k,div_nonneg (by positivity) k.le,(div_le_one k).2 (by linarith)⟩
theorem balance (m : ℕ) : (1-q0 m)*31*u m = 13*q0 m := by
  unfold q0; field_simp [ne_of_gt (numbers m).2.1]; ring
theorem pos {m : ℕ} (l : ℝ) (hl : 0≤l) (hu : l≤1/3) (f : F m) (hf : admissible f) :
    0 ≤ jreg m l f := by
  induction m with
  | zero => exact regret_nonneg _ _ _ (hf ())
  | succ m ih =>
    rw [factor]
    exact add_nonneg (mul_nonneg (by linarith) (ih _ (fun c=>hf (false,c))))
      (mul_nonneg (by linarith) (ih _ (fun c=>hf (true,c))))
theorem oracle (m : ℕ) (l : ℝ) : ∃ f : F m, admissible f ∧ jreg m l f=0 := by
  obtain ⟨g,hg,hr⟩:=oracle_attained 3 l
  refine ⟨fun _=>g,fun _=>hg,?_⟩
  induction m with
  | zero => exact hr
  | succ m ih => rw [factor]; change (1-l/2)*jreg m l (fun _=>g) + l/2*jreg m l (fun _=>g)=0; rw [ih];ring
    -- handled by rewrite below
theorem end_zero (m : ℕ) (f : F m) : jreg m 0 f = regret 3 0 (f (zeroW m)) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [factor];simpa [zeroW] using ih (fun c=>f (false,c))
theorem end_third (m : ℕ) (f : F m) (hf : admissible f) :
    u m * regret 3 (1/3) (f (zeroW m)) ≤ jreg m (1/3) f := by
  induction m with
  | zero => simp [u,base,zeroW]
  | succ m ih =>
    have h := ih (fun c=>f (false,c)) (fun c=>hf (false,c))
    have k := pos (1/3) (by norm_num) le_rfl _ (fun c=>hf (true,c))
    rw [factor];simp only [u,pow_succ,zeroW] at *
    linarith
theorem lower (m : ℕ) (f : F m) (hf : admissible f) :
    K m ≤ max (jreg m 0 f) (jreg m (1/3) f) := by
  let s := sumW 3 (inside (f (zeroW m)))
  have h0 := end0 _ (hf (zeroW m))
  have h1 := end1 _ (hf (zeroW m))
  have h1' := (mul_le_mul_of_nonneg_left h1 (numbers m).1.le).trans (end_third m f hf)
  rw [← end_zero] at h0
  by_cases hh : 12*q0 m ≤ s
  · apply le_trans _ (le_max_left ..);unfold K;dsimp [s] at hh;linarith
  · apply le_trans _ (le_max_right ..);unfold K
    have hs := mul_le_mul_of_nonneg_left (le_of_not_ge hh) (numbers m).1.le
    dsimp [s] at hs; nlinarith only [hs,h1',balance m]
end
end CalLaw
