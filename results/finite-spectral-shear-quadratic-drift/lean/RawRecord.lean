import RawDisk
import QuadRaw
noncomputable section
namespace RawSection
open PhaseLC QuadLC
/-- This record is a function of the observed phasor alone. A caller may put
any number of controls, axes, sidebands, conjugate partners and dark/DC
coordinates into I. The finite-device specialization must *prove* its truths
have this form; it is not a premise for the raw upper bound. -/
inductive Tag where | lo | hi | loConj | hiConj | inert
def mkY (v α : ℝ) (C z dc : ℂ) : Tag → ℂ
  | .lo => (v:ℂ)*C*(Real.cos α:ℂ)
  | .hi => (v:ℂ)*C*z*(Real.cos α:ℂ)
  | .loConj => star ((v:ℂ)*C*(Real.cos α:ℂ))
  | .hiConj => star ((v:ℂ)*C*z*(Real.cos α:ℂ))
  | .inert => dc

def trueCenter (v q e : ℝ) (C dc : ℂ) : Tag → ℂ
  | .lo => (v:ℂ)*C*cis (e/2)
  | .hi => (v:ℂ)*C*cis q*cis (e/2)
  | .loConj => star ((v:ℂ)*C*cis (e/2))
  | .hiConj => star ((v:ℂ)*C*cis q*cis (e/2))
  | .inert => dc

theorem full_fibre_disk {I : Type*} (v η q e : ℝ) (he : 0≤η) (hlt : η<v)
    (ht : |e|≤2*Real.arcsin (η/v)) (C D : I→ℂ) (hC : ∀ i,‖C i‖=1)
    (tag : I→Tag) :
    ∀ i, ‖mkY v (Real.arcsin (η/v)) (C i) (cis (q+e)) (D i) (tag i) -
      trueCenter v q e (C i) (D i) (tag i)‖ ≤ η := by
  intro i
  have ⟨hl,hh⟩ := common_pair v η q e he hlt ht (C i) (hC i)
  cases tag i with
  | lo => exact hl
  | hi => exact hh
  | loConj => simpa only [mkY,trueCenter,←star_sub,norm_star] using hl
  | hiConj => simpa only [mkY,trueCenter,←star_sub,norm_star] using hh
  | inert => simpa only [mkY,trueCenter,sub_self,norm_zero] using he

theorem readback (v α : ℝ) (hv : 0<v) (hα : 0<Real.cos α)
    (c z dc : ℂ) (hc : c≠0) (hz : ‖z‖=1) :
    unit (mkY v α c z dc .hi / mkY v α c z dc .lo)=z := by
  have hn : (v:ℂ)≠0 := by exact_mod_cast hv.ne'
  have hp : (Real.cos α:ℂ)≠0 := by exact_mod_cast hα.ne'
  have eqr : mkY v α c z dc .hi / mkY v α c z dc .lo = z := by
    unfold mkY; field_simp [hc,hn,hp]
  rw [eqr,unit,hz]; simp
end RawSection
