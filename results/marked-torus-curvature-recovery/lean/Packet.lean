import Lean
set_option autoImplicit false
namespace MarkedPacket
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Ring cardinal, defined by the number of points, including the empty grid. -/
def card : Nat → R | 0 => 0 | n+1 => card n + 1

/-- Sum of squares over x,x+2p,...,x+2(n-1)p. -/
def row (p : R) : Nat → R → R
| 0, _ => 0
| n+1, x => x^2 + row p n (x+2*p)

/-- Actual double finite sum, not an assigned formula for a variance. -/
def grid (m : Nat) (p q : R) : Nat → R → R
| 0, _ => 0
| n+1, x => row q m x + grid m p q n (x+2*p)

theorem row_formula (n : Nat) (p x : R) :
  3 * row p n x = card n *
    (3*x^2 + 6*x*p*(card n - 1) + 2*p^2*(card n-1)*(2*card n-1)) := by
  induction n generalizing x with
  | zero => simp only [row, card]; grind
  | succ n ih =>
    simp only [row, card]
    have h := ih (x+2*p)
    grind

theorem grid_formula (n m : Nat) (p q x : R) :
  3 * grid m p q n x = card n * card m *
    (3*x^2 + 6*x*(p*(card n-1) + q*(card m-1))
     + 2*p^2*(card n-1)*(2*card n-1)
     + 2*q^2*(card m-1)*(2*card m-1)
     + 6*p*q*(card n-1)*(card m-1)) := by
  induction n generalizing x with
  | zero => simp only [grid, card]; grind
  | succ n ih =>
    simp only [grid, card]
    have h := ih (x+2*p)
    have j := row_formula m q x
    grind

/-- Each v_j=2j-(length-1), where j begins at zero. This is the
second moment numerator of the actual symmetrized frequency overlap. -/
def centered (n m : Nat) (p q : R) : R :=
  grid m p q n (-(p*(card n-1)+q*(card m-1)))

theorem centered_packet_second (n m : Nat) (p q : R) :
  3 * centered n m p q =
  card n * card m * (((card n)^2-1)*p^2 + ((card m)^2-1)*q^2) := by
  unfold centered
  rw [grid_formula]
  grind

/-- k^T G k-(k-m)^T G(k-m), directly as a polynomial, for a symmetric marked metric. -/
def energy (a b c u v : R) : R := a*u^2 + 2*b*u*v + c*v^2
theorem energy_shift (a b c u v h k : R) :
  energy a b c u v - energy a b c (u-h) (v-k)
   = (2*u-h)*(a*h+b*k) + (2*v-k)*(b*h+c*k) := by
  unfold energy
  grind

theorem metric_packet_second (n m : Nat) (a b c h k : R) :
  3 * centered n m (a*h+b*k) (b*h+c*k) = card n * card m *
    (((card n)^2-1)*(a*h+b*k)^2 + ((card m)^2-1)*(b*h+c*k)^2) :=
  centered_packet_second _ _ _ _

#print axioms row_formula
#print axioms grid_formula
#print axioms centered_packet_second
#print axioms energy_shift
#print axioms metric_packet_second
end MarkedPacket

namespace MarkedPacket
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Four raw second-moment numerators. d=2N in the square-packet experiment.
No division or nonzero assumptions have been put into these definitions. -/
def xRead (d : Nat) (a b : R) : R := 3 * centered d (d+1) a b
def yRead (d : Nat) (b c : R) : R := 3 * centered (d+1) d b c
def plusRead (d : Nat) (a b c : R) : R := 3 * centered d d (a+b) (b+c)
def minusRead (d : Nat) (a b c : R) : R := 3 * centered d d (a-b) (b-c)

/-- The recovered diagonal is the actual diagonal of G^2, not that of
an assumed isotropic continuum model. d=0,1 give degeneracies encoded by
the common polynomial factor (the physical hypothesis is d=2N>=2). -/
theorem recover11 (d : Nat) (a b c : R) :
  (card d+1)*(plusRead d a b c + minusRead d a b c) +
   2*card d*(xRead d a b - yRead d b c) =
   4*(card d)^2*(card d+1)*((card d)^2-1)*(a^2+b^2) := by
  simp only [plusRead,minusRead,xRead,yRead,centered_packet_second,card]
  grind

theorem recover22 (d : Nat) (a b c : R) :
  (card d+1)*(plusRead d a b c + minusRead d a b c) -
   2*card d*(xRead d a b - yRead d b c) =
   4*(card d)^2*(card d+1)*((card d)^2-1)*(b^2+c^2) := by
  simp only [plusRead,minusRead,xRead,yRead,centered_packet_second,card]
  grind

theorem recover12 (d : Nat) (a b c : R) :
  (card d+1)*(plusRead d a b c - minusRead d a b c) =
   4*(card d)^2*(card d+1)*((card d)^2-1)*(a*b+b*c) := by
  simp only [plusRead,minusRead,centered_packet_second]
  grind

#print axioms recover11
#print axioms recover22
#print axioms recover12
end MarkedPacket

namespace MarkedPacket
/-- Signed readout component h. Intersection of [-N,N] with h+[-N,N].
The biconditional is valid even if these intervals are disjoint. -/
def low (N h : Int) : Int := if 0 ≤ h then h-N else -N
def side (N h : Int) : Int := 2*N+1-(if 0 ≤ h then h else -h)

theorem overlap_index (N h u : Int) :
  (-N ≤ u ∧ u ≤ N ∧ -N ≤ u-h ∧ u-h ≤ N) ↔
  (0 ≤ u-low N h ∧ u-low N h < side N h) := by
  unfold low side
  by_cases e : 0 ≤ h <;> simp only [e, ite_true, ite_false] <;> omega

theorem centered_index (N h j : Int) :
  2*(low N h+j)-h = 2*j-(side N h-1) := by
  unfold low side
  by_cases e : 0 ≤ h <;> simp only [e, ite_true, ite_false] <;> omega

#print axioms overlap_index
#print axioms centered_index
end MarkedPacket
