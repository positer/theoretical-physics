import PhysicalGate
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
open Filter Topology
namespace QStrip
noncomputable section

/-- Slopes of the actual operational gate H=ε/w derived from the analytic
width equation (not inferred from a decimal or postulated as coefficients). -/
theorem width_deriv_eq {r t : ℝ} (hr : 0<r) (ht : t<15/8) :
    HasDerivAt (levelwidth r)
      (-(32*r)*(15/8-t)/(1+32*r*levelwidth r t)) t := by
  have hh := (levelwidth_spec hr ht).1
  have hdiff : DifferentiableAt ℝ (levelwidth r) t := by
    unfold levelwidth
    fun_prop (disch := positivity)
  have g := hdiff.hasDerivAt
  have base : HasDerivAt (fun y : ℝ => 15/8-y) (-1) t := HasDerivAt.const_sub _ (hasDerivAt_id t)
  have calcD := HasDerivAt.sub (HasDerivAt.const_mul (16*r) (HasDerivAt.sub (base.pow 2) (g.pow 2))) g
  have heq : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 t]
      (fun y : ℝ => 16*r*((15/8-y)^2-(levelwidth r y)^2)-levelwidth r y) :=
    (eventually_lt_nhds ht).mono (fun y hy => (sub_eq_zero.mpr (levelwidth_spec hr hy).2).symm)
  have ident := (calcD.congr_of_eventuallyEq heq).unique (hasDerivAt_const t (0:ℝ))
  dsimp at ident
  have den : 0<1+32*r*levelwidth r t := by positivity
  convert g using 1
  apply (div_eq_iff den.ne').2
  nlinarith only [ident]

/-- Input r=h/(16(z²−h²)), ε=hS. Verifies the actual endpoint gate value and
slope for any physically positive contact h<z, with z=15/8−t. -/
theorem contact_value_slope {t h S : ℝ} (hh : 0<h) (hhz : h<15/8-t) :
    let z := (15/8:ℝ)-t
    let r := h/(16*(z^2-h^2))
    let ε := h*S
    gate ε r t = S ∧ HasDerivAt (gate ε r) (2*z*S/(z^2+h^2)) t := by
  dsimp only
  let z := (15/8:ℝ)-t
  let r := h/(16*(z^2-h^2))
  let w := levelwidth r t
  change gate (h*S) r t=S ∧ HasDerivAt (gate (h*S) r) (2*z*S/(z^2+h^2)) t
  have hz : h<z := hhz
  have hzp : 0<z := hh.trans hz
  have hd : 0<z^2-h^2 := by nlinarith [mul_pos (sub_pos.mpr hz) (add_pos hzp hh)]
  have hr : 0<r := by dsimp [r]; positivity
  have ht : t<15/8 := by dsimp [z] at hzp; linarith
  obtain ⟨hw,we⟩ := levelwidth_spec hr ht
  change 16*r*(z^2-w^2)=w at we
  change 0<w at hw
  have eh : 16*r*(z^2-h^2)=h := by dsimp [r]; field_simp
  have eq : w=h := by
    rcases lt_trichotomy w h with lo|eq|hi
    · have e := mul_pos hr (mul_pos (sub_pos.mpr lo) (add_pos hh hw))
      nlinarith only [e,we,eh,lo]
    · exact eq
    · have e := mul_pos hr (mul_pos (sub_pos.mpr hi) (add_pos hh hw))
      nlinarith only [e,we,eh,hi]
  constructor
  · change h*S/w=S; rw [eq]; field_simp
  · have dg := (hasDerivAt_const t (h*S)).div (width_deriv_eq hr ht) hw.ne'
    change HasDerivAt (gate (h*S) r) ((0*w-(h*S)*(-(32*r)*z/(1+32*r*w)))/w^2) t at dg
    rw [eq] at dg
    convert dg using 1
    have den : 0<1+32*r*h := by positivity
    have dz : 0<z^2+h^2 := by positivity
    field_simp [dz.ne',den.ne',hh.ne']
    nlinarith only [show 16*r*(z^2-h^2)*z*S=h*z*S by rw [eh],
      show 16*r*(z^2-h^2)*h*z*S=h*h*z*S by rw [eh]]

/-- Signed polynomial numerator of H′−4v/K; the candidate support value and
slope are the published extremal family's exact values at T(v). -/
def Pcrit (v : ℝ) :=
  16*v^7+48*v^5-108*v^4+48*v^3-168*v^2+277*v-60

theorem polynomial_contact_defect (v : ℝ) (h2 : v^2≠1)
    (hz : 0 < (15/8-(v+v^3)/2)^2+(3/4-(v+v^3)/2)^2) :
    let t := (v+v^3)/2
    let z := (15/8:ℝ)-t
    let h := (3/4:ℝ)-t
    let S := 1/((1-v^2)*(1-v^4))
    let K := (1-v^2)*(1-v^4)^2
    (2*z*S/(z^2+h^2)-4*v/K)*
        (16*(1-v^2)^3*(1+v^2)^2*(z^2+h^2)) = -Pcrit v := by
  dsimp only
  have he : 1-v^4=(1-v^2)*(1+v^2) := by ring
  have d1 : 1-v^2≠0 := sub_ne_zero.mpr (Ne.symm h2)
  have d2 : 1+v^2≠0 := by positivity
  have cancel (a b m u : ℝ) (hu : u≠0) : (a/u-b)*(m*u)=(a-b*u)*m := by field_simp
  rw [cancel _ _ _ _ hz.ne',he]
  unfold Pcrit
  field_simp [d1,d2,hz.ne']
  ring

end
end QStrip
