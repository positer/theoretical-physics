import FiniteDevice
import TwirlRoot

noncomputable section
open scoped BigOperators
namespace RetainedLC
open PhaseLC
variable {A : Type*}
abbrev Basis (A : Type*) := A × Mode
abbrev Kernel (A : Type*) := Basis A → Basis A → ℂ
abbrev Mask (A : Type*) := A → A → ℂ

/-- Physical finite density matrices supported on s: trace one, Hermitian, and
    their complex quadratic form is nonnegative. Stronger results below hold
    even for unrestricted kernels. All expectations use only supported indices. -/
structure State (s : Finset (Basis A)) where
  entry : Kernel A
  herm : ∀ x ∈ s, ∀ y ∈ s, entry y x = star (entry x y)
  trace_one : (∑ x ∈ s, entry x x) = 1
  positive : ∀ f : Basis A → ℂ,
    0 ≤ (∑ x ∈ s, ∑ y ∈ s, star (f x) * entry x y * f y).re

/-- Disk eigenmode a carries angular label ell a and radial-disk energy lambda a.
    The remaining part is (k+boost+(σ−ell a)h)^T G (k+boost+(σ−ell a)h).
    An additive branch-wide scalar cancels in the phase difference. -/
def lcEnergy (ell : A → ℤ) (rad : A → ℝ) (g₁ g₂ g₃ : ℝ)
   (h : Disp) (boost : Mode) (σ : ℝ) (x : Basis A) : ℝ :=
  rad x.1 + energy g₁ g₂ g₃ x.2
    ((boost.1 : ℝ) + (σ-(ell x.1 : ℝ))*h.1,
     (boost.2 : ℝ) + (σ-(ell x.1 : ℝ))*h.2)

/-- Evolute the matrix and translate it; select the nonzero measured Fourier
    mode by k−k'=m. The identity below in fact also applies at m=0. -/
def amplitude (rho : Kernel A) (E : Basis A → ℝ) (t : ℝ) (d : Disp) (m : Mode)
    (x y : Basis A) : ℂ :=
  if (x.2.1-y.2.1,x.2.2-y.2.2)=m then rho x y *
    cis (-(t*(E x-E y)) - dotDisp m d) else 0

def integral (s : Finset (Basis A)) (B : Kernel A) (W : Mask A) : ℂ :=
  ∑ x ∈ s, ∑ y ∈ s, B x y * W y.1 x.1

/-- Actual D_j W D_j^{-1} entries. This rotates only the unknown disk detector. -/
def rotated (J j : ℕ) (ell : A → ℤ) (W : Mask A) (a b : A) : ℂ :=
  (zeta J ^ (ell a))^j * W a b / (zeta J ^ (ell b))^j

theorem rotated_unitary_entry (J j : ℕ) (hJ : 0 < J) (ell : A → ℤ) (W : Mask A) (a b : A) :
    rotated J j ell W a b =
    (zeta J ^ (ell a))^j * W a b * star ((zeta J ^ (ell b))^j) := by
  have hu : ‖(zeta J ^ (ell b))^j‖ = 1 := by
    rw [norm_pow, norm_zpow, (zeta_primitive J hJ).norm'_eq_one (Nat.ne_of_gt hJ),
        one_zpow, one_pow]
  exact congrArg (fun w : ℂ => (zeta J ^ (ell a))^j * W a b * w) (Complex.inv_eq_conj hu)

theorem rotated_entry (J j : ℕ) (hJ : 0 < J) (ell : A → ℤ) (W : Mask A) (a b : A) :
    rotated J j ell W a b = (zeta J ^ (ell a - ell b))^j * W a b := by
  have hz := (zeta_primitive J hJ).ne_zero (Nat.ne_of_gt hJ)
  rw [rotated,zpow_sub₀ hz,div_pow]
  ring

def avg (J : ℕ) (f : ℕ → ℂ) : ℂ := (J : ℂ)⁻¹ * ∑ j ∈ Finset.range J, f j

theorem avg_entry (J : ℕ) (hJ : 0 < J) (ell : A → ℤ) (W : Mask A) (a b : A) :
    avg J (fun j => rotated J j ell W a b) =
    if (J : ℤ) ∣ ell a - ell b then W a b else 0 := by
  simp only [avg,rotated_entry J _ hJ, ← Finset.sum_mul,cyclic_character_sum J hJ]
  have hz : (J : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hJ
  split_ifs <;> simp [hz]

theorem avg_finset {T : Type*} (J : ℕ) (s : Finset T) (f : ℕ → T → ℂ) :
    avg J (fun j => ∑ x ∈ s, f j x) = ∑ x ∈ s, avg J (fun j => f j x) := by
  unfold avg
  rw [Finset.sum_comm,Finset.mul_sum]

theorem avg_scale (J : ℕ) (b : ℂ) (f : ℕ → ℂ) :
    avg J (fun j => b * f j) = b * avg J f := by
  simp only [avg,← Finset.mul_sum]; ring

theorem finite_selection (s : Finset (Basis A)) (B : Kernel A) (J : ℕ)
    (hJ : 0 < J) (ell : A → ℤ) (W : Mask A) :
    avg J (fun j => integral s B (rotated J j ell W)) =
    integral s B (fun a b => if (J : ℤ) ∣ ell a - ell b then W a b else 0) := by
  unfold integral
  rw [avg_finset]
  apply Finset.sum_congr rfl; intro x hx
  rw [avg_finset]
  apply Finset.sum_congr rfl; intro y hy
  rw [avg_scale, avg_entry J hJ]

theorem lc_detector_selection (s : Finset (Basis A)) (rho : State s)
    (ell : A → ℤ) (rad : A → ℝ) (g₁ g₂ g₃ : ℝ) (h : Disp) (boost : Mode) (σ t : ℝ)
    (d : Disp) (m : Mode) (J : ℕ) (hJ : 0 < J) (W : Mask A) :
    let B := amplitude rho.entry (lcEnergy ell rad g₁ g₂ g₃ h boost σ) t d m
    avg J (fun j => integral s B (rotated J j ell W)) =
      ∑ x ∈ s, ∑ y ∈ s, B x y *
        (if (J : ℤ) ∣ ell y.1 - ell x.1 then W y.1 x.1 else 0) :=
  finite_selection s _ J hJ ell W

theorem lc_narrow_support (s : Finset (Basis A)) (rho : State s)
    (ell : A → ℤ) (rad : A → ℝ) (g₁ g₂ g₃ : ℝ) (h : Disp) (boost : Mode) (σ t : ℝ)
    (d : Disp) (m : Mode) (J : ℕ) (hJ : 0 < J) (W : Mask A)
    (width : ∀ x ∈ s, ∀ y ∈ s, |ell y.1 - ell x.1| < (J : ℤ)) :
    let B := amplitude rho.entry (lcEnergy ell rad g₁ g₂ g₃ h boost σ) t d m
    avg J (fun j => integral s B (rotated J j ell W)) =
      integral s B (fun a b => if ell a = ell b then W a b else 0) := by
  dsimp only
  rw [finite_selection s _ J hJ]; unfold integral
  apply Finset.sum_congr rfl; intro x hx
  apply Finset.sum_congr rfl; intro y hy
  simp only [narrow_dvd_iff J hJ (width x hx y hy)]
/-- Angular bandwidth of the detector, independent of the state-support alternative. -/
theorem bandlimited_mask (s : Finset (Basis A)) (B : Kernel A)
    (ell : A → ℤ) (W : Mask A) (J : ℕ) (hJ : 0 < J)
    (band : ∀ a b, (J : ℤ) ≤ |ell a - ell b| → W a b = 0) :
    avg J (fun j => integral s B (rotated J j ell W)) =
       integral s B (fun a b => if ell a = ell b then W a b else 0) := by
  rw [finite_selection s _ J hJ]
  unfold integral
  apply Finset.sum_congr rfl; intro x hx
  apply Finset.sum_congr rfl; intro y hy
  by_cases w : |ell y.1 - ell x.1| < (J : ℤ)
  · simp only [narrow_dvd_iff J hJ w]
  · simp [band y.1 x.1 (le_of_not_gt w)]

end RetainedLC
