import Operational
namespace Nielsen.Flat
open Matrix Finset Nielsen.Discriminate Nielsen.Operational
open scoped Matrix ComplexOrder
variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
theorem equal_diag (Q : Matrix α ι ℂ) (q : ℝ) (w : ι→ℂ)
    (he : (Qᴴ*Q)*ᵥw=(q:ℂ) • w) (hu : ∀ i, star (w i)*w i=1)
    (hdet : IsUnit (Qᴴ*Q).det) (p : ι→ℝ) (hp : Achieves Q p) :
    ∑ i,p i ≤ q * (Fintype.card ι:ℝ) := by
  have hr := (physical_iff Q p (born_nonneg _ _ hp) hdet).mp hp
  have hh := hr.dotProduct_mulVec_nonneg w
  rw [Matrix.sub_mulVec,he, dotProduct_sub, dotProduct_smul,smul_eq_mul] at hh
  have h1 : star w ⬝ᵥ w = (Fintype.card ι:ℂ) := by
    change ∑ i, star (w i) * w i = _
    simp only [hu,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  have h2 : star w ⬝ᵥ diagonal (fun i => (p i:ℂ)) *ᵥ w = ((∑ i,p i:ℝ):ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_sum]
    apply sum_congr rfl; intro i _
    calc star (w i) * ((p i:ℂ) * w i) = (p i:ℂ) * (star (w i) * w i) := by ring
         _ = _ := by rw [hu,mul_one]
  rw [h1,h2] at hh
  exact_mod_cast (sub_nonneg.mp hh)
theorem flat_optimal (Q : Matrix α ι ℂ) (q : ℝ) (w : ι→ℂ)
    (he : (Qᴴ*Q)*ᵥw=(q:ℂ) • w) (hu : ∀ i, star (w i)*w i=1)
    (hdet : IsUnit (Qᴴ*Q).det) (hq : 0≤q)
    (hr : (Qᴴ*Q-diagonal (fun _ => (q:ℂ))).PosSemidef) :
    Achieves Q (fun _ => q) ∧ ∀ p, Achieves Q p → ∑ i,p i ≤ q * (Fintype.card ι:ℝ) :=
  ⟨(physical_iff Q (fun _ => q) (fun _ => hq) hdet).mpr hr, equal_diag Q q w he hu hdet⟩
#print axioms flat_optimal
theorem psd_from_fourier (A W : Matrix ι ι ℂ) (l : ι → ℝ) (q c : ℝ)
    (hc : 0 < c) (h : W*Wᴴ=(c:ℂ) • (1:Matrix ι ι ℂ))
    (he : A*W=W*diagonal (fun i => (l i:ℂ))) (hq : ∀ i, q ≤ l i) :
    (A - diagonal (fun _ => (q:ℂ))).PosSemidef := by
  have hd : (diagonal (fun i => ((l i:ℂ)-(q:ℂ)))).PosSemidef := by
    apply Matrix.PosSemidef.diagonal; intro i
    change (0:ℂ) ≤ (l i:ℂ)-(q:ℂ)
    exact sub_nonneg.mpr (by exact_mod_cast hq i)
  have dsub : diagonal (fun i => (l i:ℂ)-(q:ℂ)) =
    diagonal (fun i => (l i:ℂ)) - (q:ℂ) • (1:Matrix ι ι ℂ) := by
    rw [Matrix.smul_one_eq_diagonal]; ext i j
    by_cases e : i=j <;> simp [diagonal,e]
  have ht := hd.mul_mul_conjTranspose_same W
  rw [dsub,Matrix.mul_sub, Matrix.sub_mul, ←he,Matrix.mul_assoc,h,Matrix.mul_smul,
    Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one,Matrix.smul_mul, h] at ht
  have eq : (c:ℂ) • (A - diagonal (fun _ => (q:ℂ))) =
    (c:ℂ) • A - (q:ℂ) • (c:ℂ) • (1:Matrix ι ι ℂ) := by
    rw [smul_sub,←Matrix.smul_one_eq_diagonal, smul_comm (c:ℂ) (q:ℂ)]
  rw [←eq] at ht
  have hh : (0:ℂ) ≤ ((c:ℂ)⁻¹) := by
    rw [← Complex.ofReal_inv]; exact_mod_cast (inv_nonneg.mpr hc.le)
  simpa only [smul_smul,inv_mul_cancel₀ (show (c:ℂ)≠0 by exact_mod_cast hc.ne'), one_smul] using ht.smul hh
#print axioms psd_from_fourier
end Nielsen.Flat
