import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Abel
/- Original reciprocal-frame construction. Every effect is on the actual ambient
   coordinate Hilbert space, including the complementary subspace. -/
namespace Nielsen.Measure
open Matrix
open scoped ComplexOrder Matrix
variable {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq α]

/-- A strictly positive Gram matrix for independent input columns has a canonical
left inverse inducing the orthogonal projection onto the column span. -/
theorem reciprocal (Q : Matrix α ι ℂ) (h : IsUnit (Qᴴ*Q).det) :
    ∃ L : Matrix ι α ℂ, L*Q = 1 ∧ (Q*L)ᴴ = Q*L := by
  let G := Qᴴ*Q
  refine ⟨G⁻¹*Qᴴ, ?_, ?_⟩
  · simpa only [Matrix.mul_assoc] using G.nonsing_inv_mul h
  · have hG : Gᴴ = G := by simp [G]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_nonsing_inv, hG, Matrix.mul_assoc]

/-- Positive target outcome Gram blocks and their positive Gram remainder can
all be realized simultaneously by a POVM with one inconclusive outcome. -/
theorem realize (Q : Matrix α ι ℂ) (h : IsUnit (Qᴴ*Q).det)
    (D : β → Matrix ι ι ℂ) (hD : ∀ b, (D b).PosSemidef)
    (hR : (Qᴴ*Q - ∑ b, D b).PosSemidef) :
    ∃ (E : β → Matrix α α ℂ) (E₀ : Matrix α α ℂ),
      (∀ b, (E b).PosSemidef) ∧ E₀.PosSemidef ∧ (∑ b, E b)+E₀ = 1 ∧
      (∀ b, Qᴴ * E b * Q = D b) := by
  classical
  obtain ⟨L,hL,hP⟩ := reciprocal Q h
  let P := Q*L
  have hp : Pᴴ = P := hP
  have pid : P*P = P := by
    change (Q*L)*(Q*L)=Q*L
    calc
      _ = Q*(L*Q)*L := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hL, Matrix.mul_one]
  have hproj : (1-P).PosSemidef := by
    have hh := Matrix.posSemidef_conjTranspose_mul_self (1-P)
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hp] at hh
    have e : (1-P)*(1-P)=1-P := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, pid]
      simp
    rwa [e] at hh
  let E (b : β) := Lᴴ * D b * L
  let R := Lᴴ * (Qᴴ*Q - ∑ b, D b) * L
  refine ⟨E, (1-P)+R, (fun b => (hD b).conjTranspose_mul_mul_same L),
    hproj.add (hR.conjTranspose_mul_mul_same L), ?_, ?_⟩
  · have hh : Lᴴ*(Qᴴ*Q)*L=P := by
      calc
        _ = (Q*L)ᴴ*(Q*L) := by simp [Matrix.mul_assoc]
        _ = _ := by change Pᴴ*P=P; rw [hp, pid]
    have hsum : (∑ b, E b) = Lᴴ*(∑ b, D b)*L := by
      simp only [E, Matrix.mul_sum, Matrix.sum_mul]
    rw [hsum]
    dsimp only [R]
    rw [Matrix.mul_sub, Matrix.sub_mul, hh]
    abel
  · intro b
    have hL' : Qᴴ*Lᴴ=1 := by simpa using congrArg Matrix.conjTranspose hL
    change Qᴴ*(Lᴴ*D b*L)*Q=D b
    calc
      _ = (Qᴴ*Lᴴ)*D b*(L*Q) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hL',hL,Matrix.one_mul,Matrix.mul_one]

/-- Necessity: on the physical input subspace the Gram remainder is the
compression of the actual inconclusive effect. -/
theorem necessary (Q : Matrix α ι ℂ) (D : β → Matrix ι ι ℂ) (E : β → Matrix α α ℂ)
    (E₀ : Matrix α α ℂ) (hnorm : (∑ b, E b)+E₀=1)
    (hE₀ : E₀.PosSemidef) (hc : ∀ b, Qᴴ*E b*Q=D b) :
    (Qᴴ*Q - ∑ b, D b).PosSemidef := by
  have hsum : Qᴴ*(∑ b, E b)*Q=∑ b, D b := by
    simp only [Matrix.mul_sum, Matrix.sum_mul, hc]
  have hfull := congrArg (fun A : Matrix α α ℂ => Qᴴ*A*Q) hnorm
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hsum] at hfull
  have H : Qᴴ*Q - (∑ b, D b) = Qᴴ*E₀*Q := by rw [← hfull]; abel
  rw [H]; exact hE₀.conjTranspose_mul_mul_same Q

#print axioms reciprocal
#print axioms realize
#print axioms necessary
end Nielsen.Measure
