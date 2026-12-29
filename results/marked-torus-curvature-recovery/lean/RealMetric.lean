import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

open scoped MatrixOrder Matrix.Norms.L2Operator
namespace TorusBridge

/-- CFC square-root uniqueness on the actual real positive semidefinite matrix cone. -/
theorem metric_square_injective {n : Type} [Fintype n] [DecidableEq n]
    (G H : Matrix n n ℝ) (hG : G.PosSemidef) (hH : H.PosSemidef) :
    G * G = H * H ↔ G = H :=
  CFC.mul_self_eq_mul_self_iff G H hG.nonneg hH.nonneg

#print axioms metric_square_injective
end TorusBridge
