import CalBlock
import RawGrid
noncomputable section
namespace CalShear
open PhaseLC RetainedLC SignedLC ClockLC PulseLC RawSection
def ax1 : Mode := (1,0)
def ax2 : Mode := (0,1)
def angular (l : ℤ) := l= -1 ∨ l=0 ∨ l=1
def spinB (L : Blocks→Bool) (x : Label) : ℤ :=
  if x.2 == L x.1 then 1 else 0
def signedL (L : Blocks→Bool) (b : Blocks) : ℤ := if L b then 1 else -1
def radialB (T : ℝ) (k : Blocks→ℕ) (x : Label) : ℝ :=
  if x.2 then 2*Real.pi*(k x.1)/(5*T) else 0

theorem gapB (axis : Blocks→Mode) (ax : ∀b,axis b=ax1 ∨ axis b=ax2)
  (L : Blocks→Bool) (k : Blocks→ℕ) (T g : ℝ) (h : Disp) (b : Blocks) :
 lcEnergy (spinB L) (radialB T k) g 0 g h (0,0) (1/2) (emb axis (b,true)) -
 lcEnergy (spinB L) (radialB T k) g 0 g h (0,0) (1/2) (emb axis (b,false)) =
 2*Real.pi*(k b)/(5*T) + g - (signedL L b:ℝ)*g*dotDisp (axis b) h := by
  cases hl : L b <;> rcases ax b with ha|ha <;>
    simp [emb_at,lcEnergy,energy,quad,spinB,radialB,signedL,hl,ha,ax1,ax2,dotDisp] <;> ring

theorem actual_blocks_device (q : Blocks→Mode) (sources : Blocks→ℕ→ℂ)
    (hsrc : ∀ b j, j<5 → ‖sources b j‖≤1) (k : Blocks→ℕ) (L : Blocks→Bool)
    (T g : ℝ) (h : Disp) : ∃ P : Device Label,
    P.s=supp q ∧ P.a=g ∧ P.b=0 ∧ P.d=g ∧ P.h=h ∧ P.σ=1/2 ∧ P.J=3 ∧
      ∀ b, P.ρ.entry (emb q (b,true)) (emb q (b,false)) = coeff (sources b) (k b) /40 := by
 let c := fun b => coeff (sources b) (k b)
 let P : Device Label := {
   s := supp q
   ρ := blockState q c (fun b => coeff_bound _ (hsrc b) _)
   n := spinB L
   rad := radialB T k
   a := g
   b := 0
   d := g
   h := h
   σ := 1/2
   J := 3
   W := fun _ _ => 1 }
 refine ⟨P,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
 intro b; simp [P,blockState,kernel,block,emb_at,c]
end CalShear
