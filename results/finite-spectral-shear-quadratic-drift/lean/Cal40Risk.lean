import Cal40Lower
noncomputable section
namespace CalShear
open PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC RawSection
/-- Signed angular uncertainty in the true forty-state experiment. -/
def radius (v η δ : ℝ) := Real.arcsin (η/v)+min (Real.arcsin (η/v)) δ

theorem threshold_lt (α δ H : ℝ) :
 α+min α δ < H ↔ α < max (H/2) (H-δ) := by
 rw [lt_max_iff]
 by_cases h : α≤δ
 · rw [min_eq_left h]; constructor
   · intro ht; left; linarith
   · rintro (r|r) <;> linarith
 · rw [min_eq_right (le_of_not_ge h)]; constructor
   · intro ht; right; linarith
   · rintro (r|r) <;> linarith

theorem actual_small_risk (n exactDC : Bool) (g T v η δ : ℝ) (p : ℤ) (r : ℝ)
 (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v) (hd : 0≤δ)
 (small : (if n then 30 else 18)*radius v η δ<Real.pi) :
 CanAuthor40 (code n) g T v η δ p exactDC r ↔ amp n (radius v η δ)≤ r := by
 rw [author_exact_iff _ _ _ _ _ _ _ _ _ hg hT hp he hlt hd,same_codes]
 have ha : 0≤Real.arcsin (η/v) := Real.arcsin_nonneg.mpr (div_nonneg he (he.trans hlt.le))
 exact exact_small n _ r (add_nonneg ha (le_min ha hd)) small

theorem actual_B_threshold (exactDC : Bool) (g T v η δ : ℝ) (p : ℤ) (r : ℝ)
 (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v) (hd : 0≤δ)
 (jump : Real.pi/30≤radius v η δ) (hc : CanAuthor40 (code true) g T v η δ p exactDC r) :
 Real.pi/5≤r :=
   jump_lower jump ((same_codes ..).1 ((author_exact_iff _ _ _ _ _ _ _ _ _ hg hT hp he hlt hd).1 hc))

/-- On the real line all shifts by nπ of the actual marked h give an
identical entire record even in a noiseless, zero source-error experiment. -/
theorem true_unwrapped_alias (u : ℕ→ℤ) (su : ∀j,u j=1 ∨ u j= -1)
  (g T v x : ℝ) (p : ℤ) (hg : 0<g) (hT : 0<T) (hp : 0<p) (hv : 0<v) :
 ∃ Y : Full, ∀ k : ℤ, Author40 u g T v 0 0 p true Y (x+k*Real.pi) := by
 let z:=obsS u 0 0 0 x (fun _=>0)
 refine ⟨section40 u g T v 0 0 p z,?_⟩
 intro k
 have hz : obsS u 0 (0+k*Real.pi) 0 (x+k*Real.pi) (fun _=>0)=z := by
   funext j; exact rep_phasor u su 0 0 0 x 0 k j
 have hg0 : Good (fun _=>0) (Real.arcsin (0/v)+min (Real.arcsin (0/v)) 0) := by intro j _; simp
 rw [←hz]
 exact section40_world u g T v 0 0 0 (0+k*Real.pi) 0 _ p _ hg hT hp le_rfl hv le_rfl hg0
end CalShear
