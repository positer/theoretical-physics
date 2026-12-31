import PulseGauge
noncomputable section
namespace PulseLC
open PhaseLC RetainedLC SignedLC ClockLC

def six : Finset (Basis Bool) :=
  {(false,(0,0)),(false,(1,0)),(false,(0,1)),(true,(0,0)),(true,(1,0)),(true,(0,1))}
def spin6 (z : Bool) : ℤ := if z then 1 else 0
def ψ6 (_ : Basis Bool) : ℂ := (((Real.sqrt 6)⁻¹ : ℝ) : ℂ)
theorem ψ6_sq (x y : Basis Bool) : ψ6 x * star (ψ6 y) = (6:ℂ)⁻¹ := by
  unfold ψ6
  have h : (Real.sqrt 6)*(Real.sqrt 6) = 6 := Real.mul_self_sqrt (by norm_num)
  rw [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,← mul_inv, h]
  norm_num
theorem ψ6_norm : (∑ x ∈ six, ψ6 x * star (ψ6 x)) = 1 := by
  simp only [ψ6_sq,Finset.sum_const,nsmul_eq_mul]
  have hc : six.card = 6 := by decide +kernel
  rw [hc]; norm_num
def state6 : State six := pureState six ψ6 ψ6_norm
def wm : Mask Bool := fun _ _ => 1

theorem six_support (x : Basis Bool) (hx : x ∈ six) : x.2 ∈ atoms := by
  simp only [six,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem six_narrow (l : ℤ) (hl : l ∈ ({1,-1}:Finset ℤ)) :
    ∀ x ∈ six, ∀ y ∈ six, |l+(spin6 y.1 - spin6 x.1)| < (3:ℤ) := by
  intro x _ y _
  simp only [Finset.mem_insert,Finset.mem_singleton] at hl
  rcases hl with rfl|rfl <;> cases hx : x.1 <;> cases hy : y.1 <;> decide +kernel

/-- A physical pure product state of six modes and a common non-dark disk
mask; matching every exposed axis and both signed angular sidebands singles
out one interference pair, hence visibility at *all* sampled times. -/
theorem six_bright (rad : Bool → ℝ) (a b d t σ : ℝ) (h : Disp) (m : Mode) (hm : m ∈ axes)
    (l : ℤ) (hl : l ∈ ({1,-1}:Finset ℤ)) :
    base six state6 spin6 rad a b d h σ 3 wm t m l ≠ 0 := by
  rw [base,readout,unaliased six _ 3 (by decide) l spin6 _ (six_narrow l hl)]
  simp only [axes,Finset.mem_insert,Finset.mem_singleton] at hm hl
  rcases hm with rfl|rfl <;> rcases hl with rfl|rfl <;>
    norm_num [integral,six,amplitude,exactMask,spin6,wm,state6,pureState,ψ6_sq,
      Prod.mk.injEq,Finset.sum_insert,dotDisp,cis_ne] <;> norm_num [ψ6]

end PulseLC
