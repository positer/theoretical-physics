import CalBlockEnergy
import CalDFTPhase
noncomputable section
namespace CalShear
open PhaseLC RetainedLC SignedLC ClockLC PulseLC RawSection
open scoped BigOperators

def baxis (b : Blocks) : Mode := if b.1 then ax2 else ax1
def defaultL (b : Blocks) := b.2.1
def freq (b : Blocks) : ℕ := b.2.2.val
def sgn (l : Bool) : ℤ := if l then 1 else -1
def cfun (bphase : ℕ→ℝ) (b : Blocks) :=
 coeff (fun j => cis ((signedL defaultL b:ℝ)*bphase j)) (freq b)
def whole (bphase : ℕ→ℝ) (g T : ℝ) (h : Disp) : Device Label where
  s := supp baxis
  ρ := blockState baxis (cfun bphase) (fun b=>coeff_bound _ (by simp) _)
  n := spinB defaultL
  rad := radialB T freq
  a := g
  b := 0
  d := g
  h := h
  σ := 1/2
  J := 3
  W _ _ := 1

theorem narrowB (bphase : ℕ→ℝ) (g T : ℝ) (h : Disp) (l : ℤ) (hl : angular l) :
  narrow (whole bphase g T h) l := by
  intro x _ z _
  change |l + (spinB _ z.1-spinB _ x.1)|<(3:ℤ)
  rcases hl with rfl|rfl|rfl <;> unfold spinB <;> split <;> split <;> decide

theorem gap_of_whole (g T : ℝ) (h : Disp) (b : Blocks) :
  let E := lcEnergy (spinB defaultL) (radialB T freq) g 0 g h (0,0) (1/2)
  E (emb baxis (b,true))-E (emb baxis (b,false)) =
  2*Real.pi*(freq b)/(5*T) + g -(signedL defaultL b:ℝ)*g*dotDisp (baxis b) h :=
  gapB baxis (fun b=>by unfold baxis; split <;> tauto) defaultL freq T g h b

def dsplit (q : Mode) (l : ℤ) (j : ℕ) (T g : ℝ) (h : Disp) :=
 cis (-(j*T)*(g-(l:ℝ)*g*dotDisp q h))

/-- Off-diagonal block contribution at its positive spatial frequency.
Finite radial synthesis and the exact spectral-energy gap are both used. -/
theorem forward_bright (bphase : ℕ→ℝ) (x l : Bool) (g T : ℝ) (h : Disp)
    (j : ℕ) (hj : j<5) (hT : 0<T) :
  let q : Mode := if x then ax2 else ax1
  let E := lcEnergy (spinB defaultL) (radialB T freq) g 0 g h (0,0) (1/2)
  (∑ k : Fin 5, (cfun bphase (x,l,k)/40)*
      cis (-(j*T)*(E (emb baxis ((x,l,k),true))-E (emb baxis ((x,l,k),false))))) =
   (1/40:ℂ)*dsplit q (sgn l) j T g h*cis ((sgn l:ℝ)*bphase j) := by
  dsimp only
  let q := if x then ax2 else ax1
  let f := fun n : ℕ => cis ((sgn l:ℝ)*bphase n)
  have factor (k : Fin 5) :
    let b : Blocks := (x,l,k)
    let E := lcEnergy (spinB defaultL) (radialB T freq) g 0 g h (0,0) (1/2)
    cfun bphase b/40*cis (-(j*T)*(E (emb baxis (b,true))-E (emb baxis (b,false)))) =
      (1/40:ℂ)*dsplit q (sgn l) j T g h*
      (coeff f k*cis (-(j*T)*(2*Real.pi*(k:ℕ)/(5*T)))) := by
    dsimp only
    rw [gap_of_whole]
    change coeff f k/40*cis (-(j*T)*(2*Real.pi*(k:ℕ)/(5*T)+g-(sgn l:ℝ)*g*dotDisp q h))=_
    have id : -(j*T)*(2*Real.pi*(k:ℕ)/(5*T)+g-(sgn l:ℝ)*g*dotDisp q h) =
        -(j*T)*(g-(sgn l:ℝ)*g*dotDisp q h)+ -(j*T)*(2*Real.pi*(k:ℕ)/(5*T)) := by ring
    rw [id,cis_add]; unfold dsplit; ring
  simp_rw [factor]
  rw [← Finset.mul_sum]
  let K := fun i : ℕ => coeff f i*cis (-(j*T)*(2*Real.pi*(i:ℝ)/(5*T)))
  change _ * (∑ i : Fin 5, K i.val)=_
  rw [Fin.sum_univ_eq_sum_range K 5]
  rw [show ∑ i∈Finset.range 5,K i=f j from radial_synthesis _ _ hj _ hT.ne']
end CalShear
