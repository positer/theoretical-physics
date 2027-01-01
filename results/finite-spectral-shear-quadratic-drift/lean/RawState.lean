import TwirlStates
noncomputable section
namespace RawSection
open PhaseLC RetainedLC
open scoped BigOperators
def support : Finset (Basis Bool) :=
  {(false,(0,0)),(false,(1,0)),(false,(0,1)),(true,(0,0)),(true,(1,0)),(true,(0,1))}
abbrev V := Basis Bool
def ket (u : V) (x : V) : ℂ := if x=u then 1 else 0
def outer (g : V → ℂ) (x y : V) := g x * star (g y)
def g0 (x : V) := ket (false,(1,0)) x + ket (true,(0,0)) x
def g4 (x : V) := ket (false,(1,0)) x
def g1 (x : V) := ket (false,(0,1)) x + ket (true,(0,0)) x
def g5 (x : V) := ket (false,(0,1)) x
def g2 (x : V) := ket (true,(1,0)) x + ket (false,(0,0)) x
def g6 (x : V) := ket (true,(1,0)) x
def g3 (x : V) := ket (true,(0,1)) x + ket (false,(0,0)) x
def g7 (x : V) := ket (true,(0,1)) x
def K (x y : V) := (outer g0 x y + outer g1 x y + outer g2 x y + outer g3 x y + outer g4 x y + outer g5 x y + outer g6 x y + outer g7 x y) / 12
theorem K_herm (x y : V) : K y x = star (K x y) := by simp [K,outer,mul_comm]
theorem K_trace : (∑ x ∈ support, K x x) = 1 := by
  norm_num [support,K,outer,g0,g1,g2,g3,g4,g5,g6,g7,ket,Prod.mk.injEq,Finset.sum_insert]
def qform (K : Kernel Bool) (f : V → ℂ) := ∑ x ∈ support, ∑ y ∈ support, star (f x) * K x y * f y
theorem outer_nonneg (g f : V → ℂ) : 0 ≤ (qform (outer g) f).re := by
  rw [qform]
  change 0 ≤ (∑ x ∈ support, ∑ y ∈ support, star (f x) * (g x*star (g y)) * f y).re
  rw [pure_quadratic support g f]
  let z := ∑ x ∈ support, star (f x) * g x
  change 0 ≤ (z*star z).re
  have h : z*star z = ((‖z‖^2 : ℝ):ℂ) := by
    simpa only [Complex.ofReal_pow,Complex.star_def] using Complex.mul_conj' z
  rw [h,Complex.ofReal_re]; positivity

theorem K_positive (f : V → ℂ) : 0 ≤ (qform K f).re := by
  have h : qform K f = (qform (outer g0) f + qform (outer g1) f + qform (outer g2) f + qform (outer g3) f + qform (outer g4) f + qform (outer g5) f + qform (outer g6) f + qform (outer g7) f) / 12 := by
    unfold qform K
    simp only [div_eq_mul_inv,mul_add,add_mul,Finset.sum_add_distrib]
    simp only [mul_assoc,mul_left_comm,mul_comm,Finset.sum_mul,Finset.mul_sum]
  rw [h]
  have c : (12:ℂ)⁻¹=(((12:ℝ)⁻¹:ℝ):ℂ) := by norm_num
  rw [div_eq_mul_inv,c,Complex.re_mul_ofReal]
  simp only [Complex.add_re]
  apply mul_nonneg _ (by positivity)
  linarith only [outer_nonneg g0 f, outer_nonneg g1 f, outer_nonneg g2 f, outer_nonneg g3 f, outer_nonneg g4 f, outer_nonneg g5 f, outer_nonneg g6 f, outer_nonneg g7 f]

def starState : State support where
  entry := K
  herm := fun x _ y _ => K_herm x y
  trace_one := K_trace
  positive := K_positive

end RawSection
