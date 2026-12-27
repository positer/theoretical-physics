import RealKernel
namespace Nielsen.Upper
open Finset Matrix Nielsen.RealKernel Nielsen.Pairs Nielsen.Review
open scoped Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def sel (k i : ι) : ℝ := if i=k then 1 else 0
def u (k i : ι) : ℝ := (Fintype.card ι:ℝ)*sel k i-1
def antis (k : ι) (e : Edge ι) := sel k e.val.1 - sel k e.val.2
theorem antis_eigen (s : ℝ) (hN : 3 ≤ Fintype.card ι) (k : ι) :
    K s *ᵥ antis k = minusSector (Fintype.card ι) s • antis k := by
  classical
  have hu : ∑ i, u k i=0 := by
    simp [u,sel,Finset.sum_sub_distrib,← Finset.mul_sum]
  have he : K s *ᵥ trim (shaped 1 (-1) (u k)) =
      minusSector (Fintype.card ι) s • trim (shaped 1 (-1) (u k)) := by
    apply extz_trim_eigen _ _ (by intro i; simp [shaped,off])
    intro i j hij
    rw [antisymmetric_eigen (1-s) s (u k) hu i j hij]
    unfold minusSector; ring
  have hv : trim (shaped 1 (-1) (u k)) = (Fintype.card ι:ℝ) • antis k := by
    funext e; simp [shaped,off,trim,u,antis,e.property]; ring
  rw [hv, Matrix.mulVec_smul] at he
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  ext e
  have H := congrFun he e
  change (Fintype.card ι:ℝ) * (K s *ᵥ antis k) e =
    minusSector (Fintype.card ι) s * ((Fintype.card ι:ℝ) * antis k e) at H
  change (K s *ᵥ antis k) e = minusSector (Fintype.card ι) s * antis k e
  apply mul_left_cancel₀ hn.ne'; linarith only [H]

theorem weights (e : Edge ι) : ∑ k, (antis k e)^2 = 2 := by
  classical
  have q (k : ι) : (antis k e)^2 = sel k e.val.1 + sel k e.val.2 := by
    have hne := e.property
    by_cases h : e.val.1=k <;> by_cases v : e.val.2=k <;>
      simp_all [antis,sel,e.property]
  simp_rw [q]; norm_num [sel,Finset.sum_add_distrib]

theorem test (s : ℝ) (p : Edge ι → ℝ) (v : Edge ι → ℝ) (lam : ℝ)
    (he : K s *ᵥ v = lam • v)
    (hq : ∀ x, (0:ℝ) ≤ x ⬝ᵥ (K s - diagonal p) *ᵥ x) :
    ∑ i, (p i * v i ^2) ≤ lam * ∑ i, v i ^2 := by
  have hh := hq v
  rw [Matrix.sub_mulVec,he, dotProduct_sub, dotProduct_smul,smul_eq_mul] at hh
  have h1 : v ⬝ᵥ v = ∑ i, v i^2 := by simp [dotProduct,pow_two]
  have h2 : v ⬝ᵥ (diagonal p *ᵥ v) = ∑ i, (p i * v i^2) := by
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    simp [Matrix.mulVec_diagonal, pow_two]; ring
  rw [h1,h2] at hh; linarith

theorem success_sum_le (s : ℝ) (p : Edge ι → ℝ) (hN : 3 ≤ Fintype.card ι)
    (hq : ∀ x, (0:ℝ) ≤ x ⬝ᵥ (K s - diagonal p) *ᵥ x) :
    ∑ i, p i ≤ pmin (Fintype.card ι) s * (Fintype.card (Edge ι) : ℝ) := by
  classical
  have h1 : K (ι:=ι) s *ᵥ trim onesOff = constantSector (Fintype.card ι) s • trim onesOff := by
    apply extz_trim_eigen _ _ (by intro i; simp [onesOff,off])
    intro i j hij; rw [constant_eigen _ i j hij]; simp [constantSector,onesOff,off,hij]
  have c := test s p _ _ h1 hq
  have hone (e : Edge ι) : trim onesOff e =1 := by simp [trim,onesOff,off,e.property]
  simp only [hone,one_pow,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at c
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => test s p _ _ (antis_eigen s hN k) hq)
  simp only [← Finset.mul_sum] at b
  rw [Finset.sum_comm, Finset.sum_comm (f:=fun k i => (antis k i)^2)] at b
  simp only [← Finset.mul_sum, weights, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,nsmul_eq_mul] at b
  unfold pmin
  by_cases H : constantSector (Fintype.card ι) s ≤ minusSector (Fintype.card ι) s
  · rw [min_eq_left H]; exact c
  · rw [min_eq_right (le_of_not_ge H)]; linarith only [b]
#print axioms success_sum_le
end Nielsen.Upper
