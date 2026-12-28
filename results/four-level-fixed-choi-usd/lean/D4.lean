import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace Nielsen.Witness
open Matrix Finset
open scoped Matrix ComplexConjugate

abbrev Gate2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev Gate4 := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ
structure Triple where
  x : ℝ
  y : ℝ
  z : ℝ
noncomputable def dot (u v : Triple) : ℝ := u.x*v.x + u.y*v.y + u.z*v.z
/-- A real-vector Pauli contraction, in the usual computational basis. -/
noncomputable def spin (v : Triple) : Gate2 :=
  !![(v.z:ℂ), (⟨v.x,-v.y⟩:ℂ); (⟨v.x,v.y⟩:ℂ), -(v.z:ℂ)]

set_option maxHeartbeats 800000 in
theorem spin_norm (v : Triple) : (spin v)ᴴ * spin v = (dot v v : ℂ) • (1:Gate2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spin, dot, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Complex.star_def] <;>
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

theorem spin_unit (v : Triple) (h : dot v v=1) : (spin v)ᴴ * spin v=1 := by
  rw [spin_norm,h];simp

set_option maxHeartbeats 800000 in
theorem spin_trace (u v : Triple) : ((spin u)ᴴ * spin v).trace = 2 * (dot u v : ℂ) := by
  simp [spin, dot, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, Complex.star_def]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

noncomputable def B (p m : Gate2) : Gate4 := Matrix.fromBlocks p 0 0 m
theorem B_mul (a b c d : Gate2) : B a b * B c d = B (a*c) (b*d) := by
  simp [B,Matrix.fromBlocks_multiply]
theorem B_star (a b : Gate2) : (B a b)ᴴ=B aᴴ bᴴ := by simp [B,Matrix.fromBlocks_conjTranspose]
theorem B_trace (a b : Gate2) : (B a b).trace=a.trace+b.trace := by
  simp [B,Matrix.trace,Matrix.diag,Fintype.sum_sum_type,Matrix.fromBlocks]
noncomputable def gate (p : ℂ) (v w : Triple) : Gate4 := B (p • spin v) (star p • spin w)

theorem scaled_prod (p q : ℂ) (a b : Gate2) :
 (p • a)ᴴ * (q • b) = (star p * q) • (aᴴ * b) := by
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem gate_unit (p : ℂ) (v w : Triple) (hp:star p*p=1) (hv:dot v v=1) (hw:dot w w=1) :
 (gate p v w)ᴴ * gate p v w = 1 := by
  have hq : star (star p)*star p=1 := by simpa [mul_comm] using hp
  simp only [gate,B_star,B_mul,scaled_prod,hp,hq,spin_unit _ hv,spin_unit _ hw,one_smul]
  exact Matrix.fromBlocks_one

theorem gate_trace (p q : ℂ) (v w u t : Triple) :
 ((gate p v w)ᴴ * gate q u t).trace/4 =
 ((star p*q) * (dot v u : ℂ) + star (star p*q) * (dot w t : ℂ))/2 := by
  simp only [gate,B_star,B_mul,B_trace,scaled_prod,Matrix.trace_smul,spin_trace,smul_eq_mul,
    star_mul,star_star]
  ring

/-- Exact inversion of the two real Gram entries from a non-axis phase. -/
theorem recover_entry (s g : ℂ) (hr:s.re≠0) (hi:s.im≠0) :
   (s*(↑(g.re/s.re+g.im/s.im):ℂ) + star s*(↑(g.re/s.re-g.im/s.im):ℂ))/2 = g := by
  apply (div_eq_iff (by norm_num : (2:ℂ)≠0)).mpr
  apply Complex.ext <;>
   simp [Complex.mul_re,Complex.mul_im,Complex.star_def] <;>
   field_simp <;> ring

theorem gate_entry (p q g : ℂ) (v w u t : Triple)
 (hr:(star p*q).re≠0) (hi:(star p*q).im≠0)
 (h₁:dot v u = g.re/(star p*q).re+g.im/(star p*q).im)
 (h₂:dot w t = g.re/(star p*q).re-g.im/(star p*q).im) :
 ((gate p v w)ᴴ * gate q u t).trace/4 = g := by
  rw [gate_trace,h₁,h₂]; exact recover_entry _ _ hr hi

/-- The actual fixed normalized vectorization (four-level system), not arbitrary parent states. -/
noncomputable def choi4 (A:Gate4) (ij : (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2)) : ℂ :=
 A ij.1 ij.2/2

theorem choi4_trace (A B : Gate4) :
 (∑ ij, star (choi4 A ij)*choi4 B ij) = (Aᴴ*B).trace/4 := by
  simp only [choi4,Fintype.sum_prod_type,Matrix.trace,Matrix.diag,Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  simp only [star_div₀, star_ofNat,div_mul_div_comm]
  norm_num; ring

#print axioms spin_norm
#print axioms spin_unit
#print axioms spin_trace
#print axioms B_mul
#print axioms B_star
#print axioms B_trace
#print axioms scaled_prod
#print axioms gate_unit
#print axioms gate_trace
#print axioms recover_entry
#print axioms gate_entry
#print axioms choi4_trace
end Nielsen.Witness

