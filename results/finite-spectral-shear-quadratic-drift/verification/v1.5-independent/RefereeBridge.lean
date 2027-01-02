import Trace5
noncomputable section
open scoped BigOperators
open PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC RawSection CalShear S5
namespace Independent15

/-- All true, calibrated, raw readings of every legal source: not restricted
to the old unit-amplitude source. In particular the brighter midpoint is legal. -/
theorem general_raw (u : ℕ → ℤ) (C : Blocks → ℂ) (hc : ∀ b, ‖C b‖ ≤ 1)
    (g T v : ℝ) (h : Disp) (D : QuadLC.Drift) (hg : known40 D v)
    (p : ℤ) (j : Fin 5) (m c : Mode) (l : ℤ) (hl : angular l) (hT : 0 < T) :
    actualS u (blockDevice C hc g T h) D T p j m l c =
    fullSpec C g T h j m l * (40*v:ℝ) *
      cis (originPhase (qorg D j) (qang D j) m l c -
        (j:ℝ)*(u j:ℝ)*(2*T*(p:ℝ)*H (blockDevice C hc g T h) m l c)) := by
  have hn : narrow (blockDevice C hc g T h) l := narrowB (fun _=>0) g T h l hl
  rw [actualS, QuadLC.physical_factor _ D T _ _ _ _ _ (by change (0:ℕ)<3; decide) hn,
    general_spectrum C hc g T h j j.isLt hT m l hl, hg]
  have E : (j:ℝ)*(QuadLC.sign (j:ℕ):ℝ)*
        (2*T*((QuadLC.sign j*u j*p:ℤ):ℝ)*H (blockDevice C hc g T h) m l c) =
        (j:ℝ)*(u j:ℝ)*(2*T*(p:ℝ)*H (blockDevice C hc g T h) m l c) := by
    rcases (show QuadLC.sign (j:ℕ)=1 ∨ QuadLC.sign (j:ℕ)= -1 by unfold QuadLC.sign;split <;> simp) with hj|hj <;>
      simp only [hj,Int.cast_mul,Int.cast_one,Int.cast_neg,one_mul,mul_one,mul_neg,neg_mul] <;> ring
  rw [E]

/-- Coordinates of the positive square root of the true Gram in this basis. -/
def absEntry (C : Blocks → ℂ) (i j : Label) : ℂ :=
  if i=j then ((‖C i.1-registered i.1‖/40:ℝ):ℂ) else 0
theorem abs_psd (C : Blocks → ℂ) (f : Label → ℂ) :
    0 ≤ (∑ i, ∑ j, star (f i)*absEntry C i j*f j).re := by
  have eq (i : Label) : (∑ j, star (f i)*absEntry C i j*f j) =
     (star (f i)*f i)*((‖C i.1-registered i.1‖/40:ℝ):ℂ) := by
    rw [Finset.sum_eq_single i]
    · simp [absEntry]; ring
    · intro j _ h; simp [absEntry,Ne.symm h]
    · simp
  simp_rw [eq]
  rw [Complex.re_sum]
  apply Finset.sum_nonneg;intro i _
  rw [Complex.re_mul_ofReal]
  have hn : star (f i)*f i = ((‖f i‖^2:ℝ):ℂ) := by
    simpa only [mul_comm,Complex.star_def,Complex.ofReal_pow] using Complex.mul_conj' (f i)
  rw [hn,Complex.ofReal_re]
  positivity
theorem abs_square (C : Blocks → ℂ) (i j : Label) :
    (∑ t : Label, absEntry C i t * absEntry C t j) = gram C i j := by
  rw [gram_entry,Finset.sum_eq_single i]
  · by_cases hh:i=j <;> simp [absEntry,hh,pow_two]
  · intro t _ ht; simp [absEntry,Ne.symm ht]
  · simp
theorem trace_of_abs (C : Blocks → ℂ) :
    (∑ i:Label,(absEntry C i i).re)/2=trDistance C := by
  unfold trDistance
  simp_rw [gram_entry]
  simp only [absEntry,ite_true,Complex.ofReal_re,Real.sqrt_sq_eq_abs,abs_div,abs_norm,
    abs_of_nonneg (by norm_num : (0:ℝ)≤40)]
end Independent15
#print axioms Independent15.general_raw
#print axioms Independent15.abs_psd
#print axioms Independent15.abs_square
#print axioms Independent15.trace_of_abs
