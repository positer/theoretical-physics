import Upper
import ComplexBridge
open Matrix Finset
open scoped Matrix ComplexOrder
namespace Nielsen.Operational
open Nielsen.RealKernel Nielsen.Pairs Nielsen.Upper Nielsen.Discriminate Nielsen.Bridge Nielsen.Review
variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
def sequences (T : Matrix α ι ℂ) : Matrix (α×α) (Edge ι) ℂ :=
  fun a e => T a.1 e.val.1 * T a.2 e.val.2
def Equi (T : Matrix α ι ℂ) (s : ℝ) : Prop :=
  ∀ i j, (Tᴴ*T) i j = if i=j then 1 else (s:ℂ)

theorem factor_gram (T : Matrix α ι ℂ) (e f : Edge ι) :
    ((sequences T)ᴴ*sequences T) e f =
      (Tᴴ*T) e.val.1 f.val.1 * (Tᴴ*T) e.val.2 f.val.2 := by
  classical
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sequences, star_mul',
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem input_gram (T : Matrix α ι ℂ) (s : ℝ) (hT : Equi T s) :
    (sequences T)ᴴ*sequences T = cm (K s) := by
  ext i j
  rw [factor_gram, hT, hT]
  by_cases h : i.val.1=j.val.1 <;> by_cases t : i.val.2=j.val.2 <;>
    simp [h,t,cm,K,entry,eq_comm]

theorem born_nonneg (Q : Matrix α ι ℂ) (p : ι → ℝ) (hq : Achieves Q p) (i : ι) :
    0 ≤ p i := by
  obtain ⟨E,_,hE,_,_,hread⟩ := hq
  have hh := (hE i).dotProduct_mulVec_nonneg (Q.col i)
  rw [hread] at hh
  simpa using hh

theorem cm_remainder (A : Matrix ι ι ℝ) (p : ι → ℝ) :
    cm (A-diagonal p)=cm A-diagonal (fun i => (p i:ℂ)) := by
  change (A-diagonal p).map Complex.ofReal=_
  rw [Matrix.map_sub _ (fun _ _ => Complex.ofReal_sub _ _)]; rw [← cm_diag]

/-- Existence of the true optimal POVM and dominance of its success rate for every
physical unambiguous POVM on two ordered, distinct input positions. Works for any
finite ambient dimension with the given unit parent Gram; no locality restriction. -/
theorem allN_two (T : Matrix α ι ℂ) (s : ℝ) (hT : Equi T s)
    (hN : 3 ≤ Fintype.card ι) (hlo : -1/((Fintype.card ι:ℝ)-1) < s) (hs : s < 0) :
    let v := pmin (Fintype.card ι) s
    Achieves (sequences T) (fun _ => v) ∧
    ∀ p, Achieves (sequences T) p →
      (∑ e, p e) / (Fintype.card (Edge ι):ℝ) ≤ v := by
  classical
  dsimp only
  have hg := input_gram T s hT
  have hdet : IsUnit ((sequences T)ᴴ * sequences T).det := by
    rw [hg]; exact cm_det_unit _ (strict_gram s hN hs hlo)
  have hn : (3:ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
  have ppos := pmin_pos _ s hn hs hlo
  constructor
  · apply (physical_iff (sequences T) _ (fun _ => ppos.le) hdet).mpr
    rw [hg, ← cm_remainder, ← Matrix.smul_one_eq_diagonal]
    exact cm_psd _ (nonneg_remainder s hN hs)
  · intro p hp
    have hu := (physical_iff (sequences T) p (born_nonneg _ _ hp) hdet).mp hp
    rw [hg, ← cm_remainder] at hu
    have hv := success_sum_le s p hN (restrict_q _ hu)
    obtain ⟨i,j,hij⟩ := (Fintype.one_lt_card_iff (α:=ι)).mp (by omega)
    have hcard : 0 < Fintype.card (Edge ι) :=
      Fintype.card_pos_iff.mpr ⟨⟨(i,j),hij⟩⟩
    exact (div_le_iff₀ (by exact_mod_cast hcard)).mpr hv

#print axioms allN_two
end Nielsen.Operational
