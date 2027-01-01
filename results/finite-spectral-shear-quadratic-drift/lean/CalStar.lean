import RawInstrument
import SwitchLower
noncomputable section
namespace CalShear
open PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC RawSection
open scoped BigOperators

/-- Six known populated eigenmodes, known trace-one source and readout, free
actual displacement h. The isotropic metric g I is fixed, not estimated. -/
def dev (g : ℝ) (h : Disp) : Device Bool :=
 { starDevice g 0 with h := h, σ := 1/2 }

set_option maxHeartbeats 1400000 in
/-- The actual negative angular sideband along +e₂ has ONE gap. -/
theorem read_base (g T : ℝ) (h : Disp) (j : ℕ) :
    bg (dev g h) T j e2 (-1) = (1/12:ℂ)*cis (-(j:ℝ)*T*(g+g*h.2)) := by
  change base six starState spin6 (fun _ => 0) g 0 g h (1/2) 3 wm _ e2 (-1) = _
  unfold ClockLC.base SignedLC.readout
  rw [unaliased six _ 3 (by decide) (-1) spin6 _ (star_narrow _ (Or.inl rfl))]
  norm_num [integral,six,amplitude,exactMask,spin6,wm,starState,K,outer,g0,g1,g2,g3,g4,g5,g6,g7,ket,
    Prod.mk.injEq,Finset.sum_insert,dotDisp,lcEnergy,energy,quad,e2] <;> ring_nf

set_option maxHeartbeats 2200000 in
/-- On the diagonal subfamily h₁=h₂ every bright signed gap acquires the
same (angular-sign dependent) carrier, including reverse-frequency partners.
DC and every dark coordinate are included in this equality. -/
theorem diag_base (g T d : ℝ) (j : ℕ) (m : Mode) (l : ℤ) (hl : line l) :
    bg (dev g (d,d)) T j m l =
      expectBase ((j:ℝ)*T*g) m l * cis ((j:ℝ)*T*(l:ℝ)*g*d) := by
  change base six starState spin6 (fun _ => 0) g 0 g (d,d) (1/2) 3 wm _ m l = _
  unfold ClockLC.base SignedLC.readout
  rw [unaliased six _ 3 (by decide) l spin6 _ (star_narrow l hl)]
  rcases hl with rfl|rfl|rfl <;>
    norm_num [integral,six,amplitude,exactMask,spin6,wm,starState,K,outer,g0,g1,g2,g3,g4,g5,g6,g7,ket,
      Finset.sum_insert,dotDisp,lcEnergy,energy,quad,expectBase,ite_mul,mul_ite] <;>
    try (by_cases hz : ((0,0):Mode)=m <;> norm_num [hz,cis] <;> done)
  all_goals
    simp only [add_mul,ite_mul,zero_mul,mul_assoc,←cis_add]
    ring_nf

theorem hrow (g : ℝ) (h : Disp) (m c : Mode) (l : ℤ) :
  H (dev g h) m l c = g*parallel m c - (l:ℝ)*g*((c.1:ℝ)*h.1+(c.2:ℝ)*h.2) := by
  simp only [H,dev,starDevice,row,metric,torVec,dotDisp,parallel]; ring

def angle (s : ℕ→ℤ) (j : ℕ) (t : ℝ) := (j:ℝ)*(s j:ℝ)*t

end CalShear
