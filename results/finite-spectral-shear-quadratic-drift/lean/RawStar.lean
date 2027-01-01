import PulseWitness
import RawState
noncomputable section
namespace RawSection
open PhaseLC RetainedLC SignedLC ClockLC PulseLC
open scoped BigOperators
def starDevice (a b : ℝ) : Device Bool where
  s := six
  ρ := starState
  n := spin6
  rad _ := 0
  a := a
  b := b
  d := a
  h := (0,0)
  σ := 0
  J := 3
  W := wm

/-- Actual signed angular DFT for the four positive bright sidebands of the common mixed state. -/
theorem star_base_bright (a b T : ℝ) (j : ℕ) (m : Mode) (hm : m ∈ axes)
    (l : ℤ) (hl : l ∈ ({1,-1}:Finset ℤ)) :
    bg (starDevice a b) T j m l = (1/12:ℂ)*cis (-((j:ℝ)*T*a)) := by
  change base six starState spin6 (fun _ => 0) a b a (0,0) 0 3 wm _ m l = _
  unfold ClockLC.base SignedLC.readout
  rw [unaliased six _ 3 (by decide) l spin6 _ (six_narrow l hl)]
  simp only [axes,Finset.mem_insert,Finset.mem_singleton] at hm hl
  rcases hm with rfl|rfl <;> rcases hl with rfl|rfl <;>
    norm_num [integral,six,amplitude,exactMask,spin6,wm,starState,K,outer,g0,g1,g2,g3,g4,g5,g6,g7,ket,
      Prod.mk.injEq,Finset.sum_insert,dotDisp,lcEnergy,energy,quad]
end RawSection
