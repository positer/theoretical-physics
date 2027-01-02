import Physical5
noncomputable section
open scoped BigOperators
open CalShear RetainedLC
namespace S5
def diff (C : Blocks→ℂ) (i j:Label) : ℂ := CalShear.kernel C (emb baxis i) (emb baxis j) -
 CalShear.kernel registered (emb baxis i) (emb baxis j)
def flip (i:Label) : Label := (i.1,!i.2)
def amp (C:Blocks→ℂ) (i:Label) : ℂ :=
 if i.2 then (C i.1 - registered i.1)/40 else star (C i.1-registered i.1)/40
theorem diff_entry (C:Blocks→ℂ) (i j:Label) :
 diff C i j=if i=flip j then amp C i else 0 := by
 rcases i with ⟨i,b⟩; rcases j with ⟨j,e⟩
 by_cases h : i=j
 · subst j; cases b <;> cases e <;> simp [diff,CalShear.kernel,flip,amp,block,sub_div,star_sub]
 · cases b <;> cases e <;> simp [diff,CalShear.kernel,h,flip]
theorem ampNorm (C:Blocks→ℂ) (i:Label) :
 ‖amp C i‖=‖C i.1-registered i.1‖/40 := by
 unfold amp; split <;> rw [norm_div] <;> norm_num only [Complex.norm_ofNat, norm_star]
theorem flip_inj : Function.Injective flip := by
 intro i j h; have h' := congrArg flip h; simpa [flip] using h'
def gram (C : Blocks→ℂ) (i j:Label) := ∑ t:Label,star (diff C t i) *diff C t j
theorem gram_entry (C : Blocks→ℂ) (i j:Label) :
 gram C i j=if i=j then (((‖C i.1-registered i.1‖/40)^2:ℝ):ℂ) else 0 := by
 unfold gram; simp_rw [diff_entry]; rw [Finset.sum_eq_single (flip i)]
 · by_cases h : i=j
   · subst j; simp only [ite_true]; have E := ampNorm C (flip i); change ‖amp C (flip i)‖ = ‖C i.1-registered i.1‖/40 at E
     rw [←E]
     simpa [Complex.star_def,mul_comm,Complex.ofReal_pow] using Complex.mul_conj' (amp C (flip i))
   · have hj : flip i ≠ flip j := fun he=>h (flip_inj he)
     simp [h,hj]
 · intro b _ hb; simp [hb]
 · simp
/-- Half sum of square roots of eigenvalues of Δ†Δ. gram_entry proves the
 *actual Gram is diagonal in the physical 40-site basis*, so its diagonal is the eigenvalue list. -/
def trDistance (C:Blocks→ℂ) :=
 (∑ i:Label, Real.sqrt ((gram C i i).re))/2
theorem trCoef (C:Blocks→ℂ) : trDistance C = coefDistance C := by
 unfold trDistance coefDistance; simp_rw [gram_entry]
 simp only [ite_true, Complex.ofReal_re,Real.sqrt_sq_eq_abs,abs_div,abs_norm,abs_of_nonneg (by norm_num : (0:ℝ)≤40)]
 rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool]
 simp only [←two_mul,div_eq_mul_inv,←Finset.sum_mul,←Finset.mul_sum]; ring
def fixedState (C:Blocks→ℂ) (G:∀q,‖C q‖≤1) := blockState baxis C G
theorem diff_physical (C:Blocks→ℂ) (G:∀q,‖C q‖≤1) (g:∀q,‖registered q‖≤1) (i j:Label) :
 (fixedState C G).entry (emb baxis i) (emb baxis j) -
 (fixedState registered g).entry (emb baxis i) (emb baxis j)=diff C i j := rfl
theorem tr_min (A:Mask) (z:Bool→ℂ) (hz:∀l,‖z l‖=1) :
 IsLeast {d:ℝ|∃C,gridOK A z C ∧ d=trDistance C} (answer A z) := by
 simp_rw [trCoef]; exact min_coef A z hz
end S5
namespace S5
open CalShear PhaseLC
set_option maxRecDepth 20000 in
theorem everyMask : ∀ (a:I→Bool), ∃ m:Mask, ∀ j, (active m j=1 ↔ a j=true) := by decide +kernel
def Km (n:ℤ) : ℝ :=
 if n=0 then 0 else if n=1 ∨ n=5 then 1 else if n=2 then (2+2*Real.sqrt 5)/5
 else if n=3 then (3+2*Real.sqrt 5)/5 else 8/5
theorem countCases : ∀ A : Mask,count A=0 ∨ count A=1 ∨ count A=2 ∨ count A=3 ∨ count A=4 ∨ count A=5 := by decide +kernel
theorem valueKm (A:Mask) : T A=5*Km (count A) := by
 unfold T evalR
 rcases countCases A with h|h|h|h|h|h <;> rw [h] <;> norm_num [valA,valB,Km] <;> ring
def signs (t:ℝ) (l:Bool) := cis ((CalShear.sgn l:ℝ)*t)
theorem signedAnswer (A:Mask) (t:ℝ) :
 answer A (signs t)=4/40*‖cis t-1‖*Km (count A) := by
 have hn : ‖cis (-t)-1‖=‖cis t-1‖ := by rw [←CalShear.cstar]; simpa using norm_star (cis t-1)
 unfold answer; simp [signs,CalShear.sgn,hn,valueKm]; ring
theorem physical_exact (A:Mask) (t:ℝ) :
 IsLeast {d:ℝ|∃C,gridOK A (signs t) C ∧ d=trDistance C} (4/40*‖cis t-1‖*Km (count A)) := by
 rw [←signedAnswer]; exact tr_min A _ (fun _=>cis_norm _)
end S5
