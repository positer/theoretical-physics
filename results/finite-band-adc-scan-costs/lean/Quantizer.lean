import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace BandADC

inductive Policy (n : ℕ) : ℕ → Type
  | done : Policy n 0
  | step {k : ℕ} (offset : ℝ) (levels : Fin n → ℝ)
      (next : (Fin n → ℤ) → Policy n k) : Policy n (k+1)

def Admissible {n k : ℕ} (W : ℝ) : Policy n k → Prop
  | .done => True
  | .step _ levels next =>
    (∀ i, levels i ∈ Set.Icc 0 W) ∧ ∀ b, Admissible W (next b)

abbrev Codes (n k : ℕ) := Fin k → Fin n → ℤ
abbrev Errors (n k : ℕ) := Fin k → Fin n → ℝ
def Bounded {n k : ℕ} (d : ℝ) (e : Errors n k) := ∀ j i, |e j i| ≤ d

noncomputable def raw (Δ θ c : ℝ) (levels noise : Fin n → ℝ) (i : Fin n) : ℤ :=
  ⌊(θ + levels i + c + noise i) / Δ⌋

noncomputable def run {n k : ℕ} (Δ θ : ℝ) : Policy n k → Errors n k → Codes n k
  | .done, _ => Fin.elim0
  | .step c levels next, e =>
    let row := raw Δ θ c levels (e 0)
    Fin.cons row (run Δ θ (next row) (fun j => e j.succ))

def zeroErr (n k : ℕ) : Errors n k := fun _ _ => 0

@[simp] theorem run_zero_get {n k : ℕ} (Δ θ c : ℝ) (l : Fin n → ℝ)
    (next : (Fin n → ℤ) → Policy n k) (e : Errors n (k+1)) :
    run Δ θ (.step c l next) e 0 = raw Δ θ c l (e 0) := by
  rfl

@[simp] theorem run_succ_get {n k : ℕ} (Δ θ c : ℝ) (l : Fin n → ℝ)
    (next : (Fin n → ℤ) → Policy n k) (e : Errors n (k+1)) (j : Fin k) :
    run Δ θ (.step c l next) e j.succ =
    run Δ θ (next (raw Δ θ c l (e 0))) (fun i => e i.succ) j := by rfl

theorem raw_between {n : ℕ} {Δ a b x c : ℝ} (hD : 0 < Δ) (l e f : Fin n → ℝ)
    (eq : raw Δ a c l e = raw Δ b c l f)
    (h₁ : ∀ i, a+e i ≤ x) (h₂ : ∀ i, x ≤ b+f i) :
    raw Δ x c l (fun _ => 0) = raw Δ a c l e := by
  funext i
  apply le_antisymm
  · rw [show raw Δ a c l e i = raw Δ b c l f i from congrFun eq i]
    apply Int.floor_mono
    apply div_le_div_of_nonneg_right _ hD.le
    linarith [h₂ i]
  · apply Int.floor_mono
    apply div_le_div_of_nonneg_right _ hD.le
    linarith [h₁ i]

theorem sandwich {n k : ℕ} {Δ a b x : ℝ} (hD : 0 < Δ) (p : Policy n k)
    (e f : Errors n k) (eq : run Δ a p e = run Δ b p f)
    (h₁ : ∀ j i, a+e j i ≤ x) (h₂ : ∀ j i, x ≤ b+f j i) :
    run Δ x p (zeroErr n k) = run Δ a p e := by
  induction p with
  | done => funext j; exact j.elim0
  | @step k c l next ih =>
    have heq : raw Δ a c l (e 0) = raw Δ b c l (f 0) := congrFun eq 0
    have hx := raw_between hD l _ _ heq (h₁ 0) (h₂ 0)
    have htail : run Δ a (next (raw Δ a c l (e 0))) (fun j => e j.succ) =
        run Δ b (next (raw Δ a c l (e 0))) (fun j => f j.succ) := by
      funext j
      have h := congrFun eq j.succ
      simp only [run_succ_get, ← heq] at h
      exact h
    have hh := ih (raw Δ a c l (e 0)) (fun j => e j.succ) (fun j => f j.succ)
      htail (fun j => h₁ j.succ) (fun j => h₂ j.succ)
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact hx
    · simp only [run_succ_get]
      change run Δ x (next (raw Δ x c l (fun _ => 0))) (zeroErr n k) i = _
      rw [hx]
      exact congrFun hh i

theorem bias_eq {n k : ℕ} (Δ x b : ℝ) (p : Policy n k) :
    run Δ (x-b) p (fun _ _ => b) = run Δ x p (zeroErr n k) := by
  induction p with
  | done => funext j; exact j.elim0
  | @step k c l next ih =>
    have hr : raw Δ (x-b) c l (fun _ => b) = raw Δ x c l (fun _ => 0) := by
      funext i
      unfold raw
      congr 2
      ring
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact hr
    · simp only [run_succ_get]
      change run Δ (x-b) (next (raw Δ (x-b) c l (fun _ => b))) _ i =
        run Δ x (next (raw Δ x c l (fun _ => 0))) (zeroErr n k) i
      rw [hr]; exact congrFun (ih _) i

def PairBound {n k : ℕ} (Δ d w : ℝ) (p : Policy n k) :=
  ∀ a b (e f : Errors n k), Bounded d e → Bounded d f →
    run Δ a p e = run Δ b p f → b-a ≤ w

def CleanBound {n k : ℕ} (Δ w : ℝ) (p : Policy n k) :=
  ∀ a b, run Δ a p (zeroErr n k) = run Δ b p (zeroErr n k) → b-a ≤ w

theorem noise_pair_iff {n k : ℕ} {Δ d w : ℝ} (hD : 0 < Δ) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (p : Policy n k) : PairBound Δ d (w+2*d) p ↔ CleanBound Δ w p := by
  constructor
  · intro hn a b heq
    have hh : run Δ (a-d) p (fun _ _ => d) = run Δ (b-(-d)) p (fun _ _ => -d) :=
      (bias_eq Δ a d p).trans (heq.trans (bias_eq Δ b (-d) p).symm)
    have h := hn _ _ _ _ (fun _ _ => by simp [abs_of_nonneg hd])
      (fun _ _ => by simp [abs_of_nonneg hd]) hh
    linarith
  · intro hc a b e f he hf heq
    by_cases hab : b-a ≤ 2*d
    · linarith
    · have sandwich' : ∀ x ∈ Set.Icc (a+d) (b-d), run Δ x p (zeroErr n k) = run Δ a p e := by
        intro x hx
        apply sandwich hD p e f heq
        · intro j i
          have := (abs_le.mp (he j i)).2
          linarith [hx.1]
        · intro j i
          have := (abs_le.mp (hf j i)).1
          linarith [hx.2]
      have hx : a+d ≤ b-d := by linarith
      have hab' := (sandwich' (a+d) ⟨le_rfl,hx⟩).trans (sandwich' (b-d) ⟨hx,le_rfl⟩).symm
      have := hc _ _ hab'
      linarith

def Recover {n k : ℕ} (Δ d r : ℝ) (p : Policy n k) :=
  ∃ dec : Codes n k → ℝ, ∀ θ e, Bounded d e → |dec (run Δ θ p e) - θ| ≤ r

theorem decoder_iff {n k : ℕ} {Δ d r : ℝ} (_hr : 0 ≤ r) (p : Policy n k) :
    Recover Δ d r p ↔ PairBound Δ d (2*r) p := by
  constructor
  · rintro ⟨dec,hh⟩ a b e f he hf h
    have h₁ := (abs_le.mp (hh a e he)).2
    have h₂ := (abs_le.mp (hh b f hf)).1
    rw [← h] at h₂
    linarith
  · intro hb
    let S : Codes n k → Set ℝ := fun y => {x | ∃ e, Bounded d e ∧ run Δ x p e = y}
    refine ⟨fun y => sInf (S y) + r, ?_⟩
    intro θ e he
    let y := run Δ θ p e
    have hm : θ ∈ S y := ⟨e,he,rfl⟩
    have lb : ∀ x ∈ S y, θ - 2*r ≤ x := by
      intro x hx
      rcases hx with ⟨f,hf,hfy⟩
      have h := hb x θ f e hf he hfy
      linarith
    have h₁ := le_csInf ⟨θ,hm⟩ lb
    have h₂ := csInf_le (show BddBelow (S y) from ⟨θ-2*r,lb⟩) hm
    apply abs_le.mpr
    change -r ≤ sInf (S y) + r - θ ∧ sInf (S y) + r - θ ≤ r
    constructor <;> linarith

theorem zero_pair_iff {n k : ℕ} (Δ w : ℝ) (p : Policy n k) :
    PairBound Δ 0 w p ↔ CleanBound Δ w p := by
  constructor
  · intro hp a b hh
    exact hp a b _ _ (fun _ _ => by simp [zeroErr]) (fun _ _ => by simp [zeroErr]) hh
  · intro h a b e f he hf eq
    have ze : ∀ g : Errors n k, Bounded 0 g → g = zeroErr n k := by
      intro g hg; funext j i; exact abs_nonpos_iff.mp (hg j i)
    rw [ze e he, ze f hf] at eq
    exact h a b eq

theorem noise_recover_iff {n k : ℕ} {Δ d r : ℝ} (hD : 0 < Δ) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (p : Policy n k) : Recover Δ d (r+d) p ↔ Recover Δ 0 r p := by
  rw [decoder_iff (by linarith : 0 ≤ r+d),decoder_iff hr,zero_pair_iff]
  convert noise_pair_iff hD hd (by linarith : 0 ≤ 2*r) p using 2 <;> ring

end BandADC

