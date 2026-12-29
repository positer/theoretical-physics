import Direct
open Finset UnitAddTorus Matrix
open scoped BigOperators
namespace TorusExact
noncomputable section
open TorusBridge

def sym (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a,b;b,a]

theorem sym_pd {a b : ℝ} (hb : 0 ≤ b) (ha : b < a) : (sym a b).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro x hx
    have nz : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! hh
      apply hx
      funext i
      fin_cases i <;> simp [hh.1,hh.2]
    have hh : 0 < (x 0)^2 + (x 1)^2 := by
      rcases nz with l|r
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero l) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero r)
    have h1 := mul_nonneg hb (sq_nonneg (x 0 + x 1))
    have h2 := mul_pos (sub_pos.mpr ha) hh
    simp [sym, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    nlinarith only [h1,h2]

theorem sym_reads (N : ℕ) (hN : 1 ≤ N) (a b : ℝ) (hb : 0 ≤ b) (ha : b < a)
    (y : X) (j : Fin 4) :
    3 * reads N (sym a b) y j = -(wt N)^2 * four (2*N) a b a j := by
  have h := (sym_pd hb ha).posSemidef
  have hs : matEnergy (sym a b) = en a b a := by
    rw [matEnergy_eq _ h]
    rfl
  simpa only [reads, obs, hs] using probe_raw N hN a b a j y

theorem sym_reads_one (a b : ℝ) (hb : 0 ≤ b) (ha : b < a) (y : X) :
    reads 1 (sym a b) y =
      ![-(2/9)*(3*a^2+8*b^2), -(2/9)*(3*a^2+8*b^2),
        -(8/9)*(a+b)^2, -(8/9)*(a-b)^2] := by
  funext j
  have h := sym_reads 1 (by decide) a b hb ha y j
  fin_cases j <;>
    norm_num [four, wt, MarkedPacket.xRead, MarkedPacket.yRead, MarkedPacket.plusRead,
      MarkedPacket.minusRead, MarkedPacket.centered, MarkedPacket.grid,
      MarkedPacket.row, MarkedPacket.card] at h ⊢ <;>
    linarith only [h]

theorem three_not_injective (y z : X) :
    ∃ G H : Matrix (Fin 2) (Fin 2) ℝ, G.PosDef ∧ H.PosDef ∧ G ≠ H ∧
      reads 1 G y 0 = reads 1 H z 0 ∧ reads 1 G y 1 = reads 1 H z 1 ∧
      reads 1 G y 2 = reads 1 H z 2 ∧ reads 1 G y 3 ≠ reads 1 H z 3 := by
  refine ⟨sym 22 11, sym 26 7, sym_pd (by norm_num) (by norm_num),
    sym_pd (by norm_num) (by norm_num), ?_, ?_⟩
  · intro h
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    norm_num [sym] at hh
  · rw [sym_reads_one 22 11 (by norm_num) (by norm_num),
        sym_reads_one 26 7 (by norm_num) (by norm_num)]
    norm_num

end
#print axioms sym_pd
#print axioms sym_reads
#print axioms sym_reads_one
#print axioms three_not_injective
end TorusExact
