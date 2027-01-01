import RawStar
noncomputable section
namespace RawSection
open PhaseLC RetainedLC SignedLC ClockLC PulseLC
open scoped BigOperators

/-- Exact readout on *all* torus frequencies (not just sampled bright axes).
Three distinct angular DFT classes use representatives -1,0,1. -/
def expectBase (q : ℝ) (m : Mode) (l : ℤ) : ℂ :=
  if l=0 then if (0,0)=m then 1 else 0 else
  (if (1,0)=m then (1/12:ℂ)*cis (-q) else 0)+
  (if (0,1)=m then (1/12:ℂ)*cis (-q) else 0)+
  (if (-1,0)=m then (1/12:ℂ)*cis q else 0)+
  (if (0,-1)=m then (1/12:ℂ)*cis q else 0)

theorem star_narrow (l : ℤ) (hl : l= -1 ∨ l=0 ∨ l=1) :
    ∀ x∈six,∀ y∈six,|l+(spin6 y.1-spin6 x.1)|<(3:ℤ) := by
  intro x _ y _
  rcases hl with rfl|rfl|rfl <;> cases hx : x.1 <;> cases hy : y.1 <;> decide +kernel

set_option maxHeartbeats 1600000 in
theorem all_star_base (a b T : ℝ) (j : ℕ) (m : Mode) (l : ℤ)
    (hl : l= -1 ∨ l=0 ∨ l=1) :
    bg (starDevice a b) T j m l = expectBase ((j:ℝ)*T*a) m l := by
  change base six starState spin6 (fun _ => 0) a b a (0,0) 0 3 wm _ m l = _
  unfold ClockLC.base SignedLC.readout
  rw [unaliased six _ 3 (by decide) l spin6 _ (star_narrow l hl)]
  rcases hl with rfl|rfl|rfl <;>
    norm_num [integral,six,amplitude,exactMask,spin6,wm,starState,K,outer,g0,g1,g2,g3,g4,g5,g6,g7,ket,
      Finset.sum_insert,dotDisp,lcEnergy,energy,quad,expectBase,ite_mul,mul_ite] <;>
    try ring
  all_goals by_cases hz : ((0,0):Mode)=m <;> norm_num [hz,cis]
end RawSection
