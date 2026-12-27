import OrderedPairs
import SpectrumScalars
import Measurement

namespace Nielsen.RealKernel
open Finset Matrix
open Nielsen.Pairs
open scoped Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Edge (ι : Type*) := {p : ι×ι // p.1 ≠ p.2}
def extz {R : Type*} [Zero R] (v : Edge ι → R) (i j : ι) : R :=
  if h : i ≠ j then v ⟨(i,j),h⟩ else 0
def trim (x : ι → ι → ℝ) (e : Edge ι) := x e.val.1 e.val.2
def K (s : ℝ) : Matrix (Edge ι) (Edge ι) ℝ := fun e f =>
  entry (1-s) s e.val.1 f.val.1 * entry (1-s) s e.val.2 f.val.2

theorem sum_z {R : Type*} [AddCommMonoid R] (v : Edge ι → R) :
    ∑ i, ∑ j, extz v i j = ∑ e, v e := by
  classical
  rw [← Fintype.sum_prod_type' (extz v)]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun p : ι×ι => p.1 ≠ p.2) (fun p => extz v p.1 p.2)]
  have h1 (p : {p : ι×ι // p.1 ≠ p.2}) : extz v p.val.1 p.val.2 = v p := by simp [extz,p.property]
  have h0 (p : {p : ι×ι // ¬ (p.1 ≠ p.2)}) : extz v p.val.1 p.val.2 = 0 := by simp [extz,p.property]
  simp [h1, h0]

theorem act_on (s : ℝ) (X : ι → ι → ℝ) (hX : ∀ i, X i i=0) (e : Edge ι) :
    (K s *ᵥ trim X) e = gramAct (1-s) s X e.val.1 e.val.2 := by
  classical
  unfold Matrix.mulVec dotProduct
  rw [← sum_z (fun f => K s e f * trim X f)]
  unfold gramAct
  congr 1
  funext k
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : k=l
  · subst l; simp [extz,hX]
  · simp [extz,h,K, trim]

theorem k_hermitian (s : ℝ) : (K (ι:=ι) s).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, K, entry]
  by_cases h : i.val.1 = j.val.1 <;> by_cases t : i.val.2 = j.val.2 <;> simp_all [eq_comm]

theorem extz_trim_eigen (s : ℝ) (X : ι → ι → ℝ) (hX : ∀ i, X i i=0)
    (v : ℝ) (hv : ∀ i j, i ≠ j → gramAct (1-s) s X i j = v*X i j) :
    K s *ᵥ trim X = v • trim X := by
  ext e
  rw [act_on s X hX e]
  exact hv _ _ e.property


open Nielsen.Review

theorem orth (s μ t : ℝ) (w v : Edge ι → ℝ) (ht : μ ≠ t)
    (hw : K s *ᵥ w = μ • w) (hv : K s *ᵥ v = t • v) : w ⬝ᵥ v = 0 := by
  have h := (k_hermitian (ι:=ι) s).star_dotProduct_mulVec_comm w v
  simp only [star_trivial, hw, hv, dotProduct_smul, smul_eq_mul] at h
  rw [dotProduct_comm v w] at h
  rcases mul_eq_zero.mp (show (μ-t)*(w ⬝ᵥ v)=0 by linarith only [h]) with h0|h0
  · exact (ht (sub_eq_zero.mp h0)).elim
  · exact h0

theorem four_roots (s μ : ℝ) (hN : 3 ≤ Fintype.card ι) (w : Edge ι → ℝ)
    (hw0 : w ≠ 0) (hw : K s *ᵥ w = μ • w) :
    μ = constantSector (Fintype.card ι) s ∨ μ = plusSector (Fintype.card ι) s ∨
    μ = minusSector (Fintype.card ι) s ∨ μ = zeroSector s := by
  classical
  by_contra! hg
  obtain ⟨hR,hC,hB,hZ⟩ := hg
  let X := extz w
  obtain ⟨hs,hu,hv,hr,hc,hx⟩ := all_four_span X hN
  let U := shaped 1 1 (upart X)
  let V := shaped 1 (-1) (vpart X)
  have h1 : K (ι:=ι) s *ᵥ trim onesOff = constantSector (Fintype.card ι) s • trim onesOff := by
    apply extz_trim_eigen _ _ (by intro i; simp [onesOff,off])
    intro i j hij; rw [constant_eigen _ i j hij]
    simp [constantSector,onesOff,off,hij]
  have h2 : K s *ᵥ trim U = plusSector (Fintype.card ι) s • trim U := by
    apply extz_trim_eigen _ _ (by intro i; simp [U,shaped,off])
    intro i j hij; exact symmetric_eigen (1-s) s _ hu _ _ hij
  have h3 : K s *ᵥ trim V = minusSector (Fintype.card ι) s • trim V := by
    apply extz_trim_eigen _ _ (by intro i; simp [V,shaped,off])
    intro i j hij
    rw [show V=shaped 1 (-1) (vpart X) by rfl,
      antisymmetric_eigen (1-s) s _ hv _ _ hij]
    unfold minusSector; ring
  have h4 : K s *ᵥ trim (residue X) = zeroSector s • trim (residue X) := by
    apply extz_trim_eigen _ _ (by intro i; simp [residue,X,extz,onesOff,shaped,off])
    intro i j _; exact zero_marginals_eigen (1-s) s _ hr hc _ _
  have e : scale (Fintype.card ι) • w = cpart X • trim onesOff + trim U + trim V + trim (residue X) := by
    funext p; simpa [X,extz,trim,U,V,p.property] using hx p.val.1 p.val.2
  have hd := congrArg (fun y => w ⬝ᵥ y) e
  simp only [dotProduct_add,dotProduct_smul,
    orth s μ _ w _ hR hw h1, orth s μ _ w _ hC hw h2,
    orth s μ _ w _ hB hw h3, orth s μ _ w _ hZ hw h4,
    smul_eq_mul, mul_zero, add_zero] at hd
  exact hw0 (dotProduct_self_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hs.ne'))

#print axioms four_roots


noncomputable def pmin (n s : ℝ) := min (constantSector n s) (minusSector n s)
theorem bottom_bound (s μ : ℝ) (hN : 3 ≤ Fintype.card ι) (hs : s<0)
    (w : Edge ι → ℝ) (hw0 : w ≠ 0) (hw : K s *ᵥ w = μ • w) :
    pmin (Fintype.card ι) s ≤ μ := by
  have hn : (3:ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
  have ⟨hp,hz⟩ := other_sectors (Fintype.card ι) s hn hs
  rcases four_roots s μ hN w hw0 hw with h|h|h|h
  · rw [h]; exact min_le_left _ _
  · rw [h]; exact (min_le_right _ _).trans hp.le
  · rw [h]; exact min_le_right _ _
  · rw [h]; exact (min_le_right _ _).trans hz.le

theorem pmin_pos (n s : ℝ) (hn : 3 ≤ n) (hs : s<0) (hlo : -1/(n-1)<s) :
    0 < pmin n s := by
  have hp : 0<n-1:=by linarith
  have hsn := (div_lt_iff₀ hp).mp hlo
  have hr : 0 < (n-1)*s^2 := mul_pos hp (sq_pos_of_ne_zero hs.ne)
  have hE : constantSector n s = (1+(n-2)*s)^2+(n-1)*s^2 := by unfold constantSector; ring
  apply lt_min
  · rw [hE]; positivity
  · unfold minusSector; apply mul_pos (by linarith); nlinarith only [hsn]

theorem eig_nonzero {γ : Type*} [Fintype γ] [DecidableEq γ] {A : Matrix γ γ ℝ}
    (h : A.IsHermitian) (i : γ) : (h.eigenvectorBasis i).ofLp ≠ 0 := by
  intro hz
  apply h.eigenvectorBasis.toBasis.ne_zero i
  apply PiLp.ext; intro j; exact congrFun hz j

theorem nonneg_remainder (s : ℝ) (hN : 3 ≤ Fintype.card ι) (hs : s < 0) :
    (K (ι:=ι) s - pmin (Fintype.card ι) s • 1).PosSemidef := by
  let p := pmin (Fintype.card ι) s
  let H := K (ι:=ι) s - p • 1
  have hH : H.IsHermitian :=
    (k_hermitian (ι:=ι) s).sub (Matrix.isHermitian_one.smul (k:=p) (by rfl))
  apply hH.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  let w := (hH.eigenvectorBasis i).ofLp
  have he : K s *ᵥ w = (p+hH.eigenvalues i) • w := by
    have t := hH.mulVec_eigenvectorBasis i
    change (K s - p • 1) *ᵥ w = hH.eigenvalues i • w at t
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at t
    rw [add_smul, add_comm]
    exact sub_eq_iff_eq_add.mp t
  have hb := bottom_bound s _ hN hs w (eig_nonzero hH i) he
  change p ≤ p + hH.eigenvalues i at hb
  change 0 ≤ hH.eigenvalues i
  linarith

theorem strict_gram (s : ℝ) (hN : 3 ≤ Fintype.card ι) (hs : s<0)
    (hlo : -1/((Fintype.card ι:ℝ)-1)<s) : (K (ι:=ι) s).PosDef := by
  have hK := k_hermitian (ι:=ι) s
  apply hK.posDef_iff_eigenvalues_pos.mpr
  intro i; apply lt_of_lt_of_le (pmin_pos _ s (by exact_mod_cast hN) hs hlo)
  exact bottom_bound _ _ hN hs _ (eig_nonzero hK i) (hK.mulVec_eigenvectorBasis i)

#print axioms nonneg_remainder
#print axioms strict_gram

end Nielsen.RealKernel
