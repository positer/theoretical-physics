/- Standalone phase-average support for the qutrit operational theorem. -/
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
noncomputable section
open scoped BigOperators ComplexConjugate
namespace NTag
variable {K : Type*} [Fintype K] [DecidableEq K]
abbrev Joint (K : Type*) := Matrix (K × Bool) (K × Bool) ℂ
def born (S : Joint K) (y x : K) : ℝ :=
  (∑ b : Bool, ∑ c : Bool, Complex.normSq (S (y,c) (x,b))) / 2
def mark21 (i : Fin 5) : Nat :=
  match i.val with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 14 | _ => 16
def gap21 (i j : Fin 5) : Fin 21 := ⟨(21+mark21 i-mark21 j)%21,Nat.mod_lt _ (by decide)⟩
theorem sidon21 : ∀ i j k l : Fin 5, gap21 i j=gap21 k l ↔
    (i=j ∧ k=l) ∨ (i=k ∧ j=l) := by decide
def relative21 (r s : Fin 21) : Fin 21 := ⟨(21+r.val-s.val)%21,Nat.mod_lt _ (by decide)⟩
theorem relative_zero : ∀ r s : Fin 21, (relative21 r s).val=0 ↔ r=s := by decide
/-- Standard cyclic-character average for any primitive complex 21st root. -/
theorem character21 (z : ℂ) (hz : z^21=1)
    (hp : ∀ k : Fin 21, k.val≠0 → z^k.val≠1) (k : Fin 21) :
    ((∑ t ∈ Finset.range 21, (z^k.val)^t)/21 : ℂ) = if k.val=0 then 1 else 0 := by
  by_cases h : k.val=0
  · simp [h]
  · rw [ite_eq_right h]
    have eq : (z^k.val)^21 = 1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,hz,one_pow]
    have sum := geom_sum_mul (z^k.val) 21
    rw [eq,sub_self,mul_eq_zero] at sum
    rcases sum with H|H
    · rw [H,zero_div]
    · exact False.elim (hp _ h (sub_eq_zero.mp H))
theorem twirl_kernel (z : ℂ) (hz : z^21=1)
    (hp : ∀ k : Fin 21, k.val≠0 → z^k.val≠1) (i j k l : Fin 5) :
    ((∑ t ∈ Finset.range 21,(z^(relative21 (gap21 i j) (gap21 k l)).val)^t)/21 : ℂ) =
    if (i=j ∧ k=l) ∨ (i=k ∧ j=l) then 1 else 0 := by
  simp only [character21 z hz hp,relative_zero,sidon21]
def cross (S : Joint K) (w : K → ℝ) (y z x j : K) : ℂ :=
    ((w x:ℂ)*(w j:ℂ)/2) * ∑ b : Bool, ∑ c : Bool,
      S (y,c) (x,b) * star (S (z,c) (j,b))
omit [Fintype K] [DecidableEq K] in
theorem cross_diag (S : Joint K) (w : K → ℝ) (y x : K) :
    cross S w y y x x = (((w x)^2 * born S y x : ℝ) : ℂ) := by
  unfold cross born
  push_cast
  simp only [Complex.mul_conj, Complex.star_def]
  ring
def phaseAvg (z : ℂ) (g : Fin 21) : ℂ :=
  (∑ t ∈ Finset.range 21, (z^g.val)^t)/21
omit [Fintype K] in
theorem phase_split (u : ℂ) (hu : u^21=1) (hp : ∀ k : Fin 21,k.val ≠ 0 → u^k.val ≠ 1)
    (tag : K ↪ Fin 5) (S : Joint K) (w : K → ℝ) (y z x j : K) :
    phaseAvg u (relative21 (gap21 (tag y) (tag x)) (gap21 (tag z) (tag j))) * cross S w y z x j =
      (if x=y then if j=z then cross S w y z x j else 0 else 0) +
      (if y=z then if j=x then if y=x then 0 else cross S w y z x j else 0 else 0) := by
  rw [phaseAvg,twirl_kernel u hu hp]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  clear hu hp
  by_cases h : x=y <;> by_cases h' : j=z <;> by_cases f : y=z <;> by_cases f' : j=x <;>
    simp_all [eq_comm]
def sector (u : ℂ) (t : ℕ) (i : Fin 5) := (u^(mark21 i))^t
def diffPh (u : ℂ) (t : ℕ) (i j : Fin 5) := sector u t i * star (sector u t j)
theorem diff_factor (u : ℂ) (hu : u^21=1) (hs : star u=u^20) (t : ℕ) (i j : Fin 5) :
    diffPh u t i j = (u^(gap21 i j).val)^t := by
  have red : ∀ i j : Fin 5, (mark21 i+20*mark21 j)%21=(gap21 i j).val := by decide
  rw [diffPh,sector,sector,star_pow,star_pow,hs,←mul_pow,←pow_mul,←pow_add,
    pow_eq_pow_mod _ hu,red]
theorem char_product (u : ℂ) (hu : u^21=1) (hs : star u=u^20) (t : ℕ) (i j k l : Fin 5) :
    diffPh u t i j * star (diffPh u t k l) =
    (u^(relative21 (gap21 i j) (gap21 k l)).val)^t := by
  have red : ∀ r s : Fin 21,(r.val+20*s.val)%21=(relative21 r s).val := by decide
  rw [diff_factor u hu hs,diff_factor u hu hs,star_pow,star_pow,hs,←mul_pow,
    ←pow_mul,←pow_add,pow_eq_pow_mod _ hu,red]

end NTag
end
namespace NTag.Flag
noncomputable section
open scoped BigOperators
variable {K L : Type*} [Fintype K] [DecidableEq K]
/-- Actual joint-system amplitudes for a pure input indexed by system and reference,
and the maximally mixed 2-dimensional bath; reference coordinates are not traced. -/
def ampRef (u : ℂ) (t : ℕ) (tag : K ↪ Fin 5) (S : Joint K) (w : K → ℝ)
    (a : K → L → ℂ) (y : K) (α : L) (b c : Bool) : ℂ :=
  ∑ x, diffPh u t (tag y) (tag x) * ((w x : ℂ)*S (y,c) (x,b)*a x α)
def raw (u : ℂ) (t : ℕ) (tag : K ↪ Fin 5) (S : Joint K) (w : K → ℝ)
    (a : K → L → ℂ) : Matrix (K × L) (K × L) ℂ := fun Y Z =>
  (1/2:ℂ) * ∑ b : Bool, ∑ c : Bool,
    ampRef u t tag S w a Y.1 Y.2 b c * star (ampRef u t tag S w a Z.1 Z.2 b c)
def labelTerm (a : K → L → ℂ) (x j : K) (α β : L) := a x α * star (a j β)
def atRef (u : ℂ) (t : ℕ) (tag : K ↪ Fin 5) (S : Joint K) (w : K → ℝ)
    (a : K → L → ℂ) (y z : K) (α β : L) : ℂ :=
  ∑ x, ∑ j, (diffPh u t (tag y) (tag x) * star (diffPh u t (tag z) (tag j))) *
     cross S w y z x j * labelTerm a x j α β
omit [DecidableEq K] in
theorem raw_eq (u : ℂ) (t : ℕ) (tag : K ↪ Fin 5) (S : Joint K) (w : K → ℝ)
    (a : K → L → ℂ) (y z : K) (α β : L) :
    raw u t tag S w a (y,α) (z,β)=atRef u t tag S w a y z α β := by
  simp only [raw,ampRef,atRef,labelTerm,cross,Complex.star_def,map_sum,map_mul,Complex.conj_ofReal]
  simp_rw [Finset.sum_mul_sum]
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (f:=fun (b c:Bool)=>_)]
  simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun (b:Bool) (x:K)=>_)]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  ring
omit [DecidableEq K] in
theorem average_expand (u : ℂ) (hu : u^21=1) (hs : star u=u^20) (tag : K ↪ Fin 5)
    (S : Joint K) (w : K → ℝ) (a : K → L → ℂ) (y z : K) (α β : L) :
    (∑ t ∈ Finset.range 21, raw u t tag S w a (y,α) (z,β))/21 =
    ∑ x, ∑ j, phaseAvg u (relative21 (gap21 (tag y) (tag x)) (gap21 (tag z) (tag j))) *
      cross S w y z x j * labelTerm a x j α β := by
  simp only [raw_eq,atRef,char_product u hu hs,phaseAvg,div_eq_mul_inv]
  rw [Finset.sum_comm,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_comm,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _
  simp only [← Finset.sum_mul]
  ring
/-- Raw twirl as the returning block plus the wrong-sector positive mixture. -/
theorem average_ref_entries (u : ℂ) (hu : u^21=1) (hs : star u=u^20)
    (hp : ∀ k : Fin 21,k.val ≠ 0 → u^k.val ≠ 1) (tag : K ↪ Fin 5)
    (S : Joint K) (w : K → ℝ) (a : K → L → ℂ) (y z : K) (α β : L) :
    (∑ t ∈ Finset.range 21, raw u t tag S w a (y,α) (z,β))/21 =
    cross S w y z y z * labelTerm a y z α β +
     (if y=z then ∑ x, if x=y then 0 else
       (((w x)^2 * born S y x : ℝ) : ℂ)*labelTerm a x x α β else 0) := by
  rw [average_expand u hu hs]
  simp only [phase_split u hu hp,add_mul,Finset.sum_add_distrib]
  by_cases h : y=z
  · subst z
    simp [Finset.sum_ite_irrel,ite_mul,cross_diag,eq_comm]
  · simp [Finset.sum_ite_irrel,ite_mul,h]
def avgMatrix (u : ℂ) (tag : K ↪ Fin 5) (S : Joint K) (w : K → ℝ)
    (a : K → L → ℂ) : Matrix (K×L) (K×L) ℂ :=
  fun Y Z => (∑ t ∈ Finset.range 21, raw u t tag S w a Y Z)/21
end
end NTag.Flag
