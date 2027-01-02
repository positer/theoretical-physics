import ZSupport
import Contact
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Filter Topology
open SACQHardware
namespace QStrip.RealSupport
noncomputable section

def T (u : ℝ) := (u+u^3)/2
def D (u : ℝ) := 1/((1-u^2)*(1-u^4))
def J (u : ℝ) := (1-u^2)*(1-u^4)^2
def L (u : ℝ) := 4*u/J u
def values (t : ℝ) := { r : ℝ | ∃ p : QStrip.Probe, p.Admissible ∧ r=|p.resp t| }
def E (t : ℝ) := sSup (values t)

def flip (p : QStrip.Probe) : QStrip.Probe := ⟨-p.c,-p.d,-p.e,-p.b,-p.a⟩
def mirror (p : QStrip.Probe) : QStrip.Probe := ⟨-p.c,p.d,-p.e,p.b,-p.a⟩

theorem flip_adm {p : QStrip.Probe} (hp : p.Admissible) : (flip p).Admissible := by
  intro x h0 h1
  have idf : (flip p).eval x = -(p.eval x) := by unfold flip Probe.eval; ring
  rw [idf,abs_neg]; exact hp x h0 h1

theorem mirror_adm {p : QStrip.Probe} (hp : p.Admissible) : (mirror p).Admissible := by
  intro x h0 h1
  have idf : (mirror p).eval x = -(p.eval (-x)) := by unfold mirror Probe.eval; ring
  rw [idf,abs_neg]; exact hp (-x) (by linarith) (by linarith)

theorem mirror_resp (p : QStrip.Probe) (t : ℝ) : (mirror p).resp t=p.resp (-t) := by
  unfold mirror Probe.resp; ring

def direct (v : ℝ) : QStrip.Probe :=
  ⟨z0 v/zc v, z1 v/zc v, z2 v/zc v, z3 v/zc v, z4 v/zc v⟩
private theorem region {u : ℝ} (hu : |u|≤2/5) : u^2≤4/25 ∧ u^4≤16/625 := by
  constructor
  · have h := pow_le_pow_left₀ (abs_nonneg u) hu 2
    norm_num [sq_abs] at h; exact h
  · have h := pow_le_pow_left₀ (abs_nonneg u) hu 4
    norm_num [abs_pow] at h
    simpa [← abs_pow, abs_of_nonneg (by positivity : 0≤u^4)] using h

theorem positive {u : ℝ} (hu : |u|≤2/5) : 0<1-u^2 ∧ 0<1-u^4 ∧ 0<D u ∧ 0<J u := by
  obtain ⟨h2,h4⟩ := region hu
  have h := show 0<1-u^2 by linarith
  have g := show 0<1-u^4 by linarith
  exact ⟨h,g,div_pos (by norm_num) (mul_pos h g),mul_pos h (sq_pos_of_pos g)⟩

private theorem param_dom {u : ℝ} (hu : 0≤u) (hb : u≤2/5) : 0≤1-2*u-u^2 := by
  have e := (region (show |u| ≤ 2/5 by simpa [abs_of_nonneg hu])).1
  linarith

private theorem direct_adm {u : ℝ} (hu : 0≤u) (hb : u≤2/5) : (direct u).Admissible :=
  zContinuousHardware u hu (param_dom hu hb)

theorem tangent_direct {u : ℝ} (hb : |u|≤2/5) (t : ℝ) :
    (direct u).resp t = D u + L u*(t-T u) := by
  obtain ⟨ha,hb',_,_⟩ := positive hb
  change (z3 u/zc u + 2*t*(z4 u/zc u))/4 = _
  unfold z3 z4 zc D L J T
  field_simp [ha.ne',hb'.ne']; ring

private theorem signed_le_pos {u : ℝ} (hu : 0≤u) (hb : u≤2/5) {p : QStrip.Probe}
    (hp : p.Admissible) : p.resp (T u) ≤ D u := by
  have h := zSupports u hu (param_dom hu hb) p.c p.d p.e p.b p.a hp
  have ha : |u|≤2/5 := by simpa [abs_of_nonneg hu]
  have eq := tangent_direct ha (T u)
  rw [sub_self, mul_zero, add_zero] at eq
  change (z3 u/zc u + 2*T u*(z4 u/zc u))/4 = D u at eq
  rw [←eq]
  unfold Probe.resp T
  rw [add_div] at h
  simp only [mul_div_assoc] at h
  linarith only [h]

theorem signed_le {u : ℝ} (hb : |u|≤2/5) {p : QStrip.Probe}
    (hp : p.Admissible) : p.resp (T u) ≤ D u := by
  rcases le_total 0 u with h|h
  · exact signed_le_pos h ((le_abs_self _).trans hb) hp
  · have vp : 0 ≤ -u := by linarith
    have vu : -u ≤ 2/5 := (neg_le_abs u).trans hb
    have g := signed_le_pos vp vu (mirror_adm hp)
    rw [mirror_resp] at g
    have transition : -(T (-u))=T u := by unfold T; ring
    rw [transition] at g
    convert g using 1 <;> unfold D <;> ring

/-- A genuine signed upper-envelope support is attained by ONE admissible
hardware polynomial throughout the two-sided parameter strip, including u=0. -/
theorem attained_tangent {u : ℝ} (hb : |u| ≤ 2/5) :
    ∃ p : QStrip.Probe, p.Admissible ∧ ∀ t, p.resp t = D u + L u*(t-T u) := by
  rcases le_total 0 u with h|h
  · exact ⟨direct u, direct_adm h ((le_abs_self _).trans hb),tangent_direct hb⟩
  · have vp : 0≤-u := by linarith
    have hg : |-u|≤2/5 := by simpa using hb
    refine ⟨mirror (direct (-u)), mirror_adm (direct_adm vp ((neg_le_abs _).trans hb)), ?_⟩
    intro t; rw [mirror_resp,tangent_direct hg]
    dsimp [D,L,J,T]; ring

theorem attained_absolute {u : ℝ} (hb : |u| ≤ 2/5) : IsGreatest (values (T u)) (D u) := by
  obtain ⟨p,hp,w⟩ := attained_tangent hb
  constructor
  · exact ⟨p,hp,by rw [w,sub_self,mul_zero,add_zero,abs_of_nonneg (positive hb).2.2.1.le]⟩
  · rintro a ⟨v,hv,rfl⟩
    apply abs_le.mpr
    have h := signed_le hb (flip_adm hv)
    have idf : (flip v).resp (T u) = -(v.resp (T u)) := by unfold flip Probe.resp; ring
    rw [idf] at h
    exact ⟨by linarith,signed_le hb hv⟩

theorem envelope_param {u : ℝ} (hb : |u|≤2/5) : E (T u)=D u :=
  (attained_absolute hb).csSup_eq

theorem t_deriv (u : ℝ) : HasDerivAt T ((1+3*u^2)/2) u := by
  unfold T
  convert ((hasDerivAt_id u).add ((hasDerivAt_id u).pow 3)).div_const 2 using 1 <;> simp <;> ring

theorem param_order : StrictMono T := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(t_deriv x).deriv]; positivity

theorem param_surjective : Function.Surjective T := by
  intro x; let m := 2*|x|+1
  have hm : 0<m := by dsimp [m]; positivity
  have H : x ∈ Set.Icc (T (-m)) (T m) := by
    have hc := pow_nonneg hm.le 3
    constructor <;> dsimp only [T]; · nlinarith only [hc,neg_abs_le x,show m=2*|x|+1 from rfl]
    · nlinarith only [hc,le_abs_self x,show m=2*|x|+1 from rfl]
  have co : Continuous T := by unfold T; fun_prop
  obtain ⟨v,_,e⟩ := intermediate_value_Icc (show -m≤m by linarith) co.continuousOn H
  exact ⟨v,e⟩

def paramIso : ℝ ≃o ℝ := param_order.orderIsoOfSurjective T param_surjective
private theorem iso_apply (u : ℝ) : paramIso u = T u := rfl

/-- Differentiate the *actual supremum* in the independent physical midpoint
t, not just its rational pullback in the shape parameter u. -/
theorem actual_envelope_deriv {u : ℝ} (hb : |u|<2/5) : HasDerivAt E (L u) (T u) := by
  obtain ⟨h2,h4,_,_⟩ := positive hb.le
  let inv := paramIso.symm
  have invval : inv (T u)=u := paramIso.symm_apply_apply u
  have iv := HasDerivAt.of_local_left_inverse (f:=T) (g:=inv) (a:=T u)
    (paramIso.symm.continuous.continuousAt)
    (show HasDerivAt T ((1+3*u^2)/2) (inv (T u)) by rw [invval]; exact t_deriv u)
    (by positivity : ((1+3*u^2)/2)≠0)
    (Filter.Eventually.of_forall (fun y => (paramIso.apply_symm_apply y)))
  have c1 := (hasDerivAt_const u (1:ℝ)).sub ((hasDerivAt_id u).pow 2)
  have c2 := (hasDerivAt_const u (1:ℝ)).sub ((hasDerivAt_id u).pow 4)
  have dd := (hasDerivAt_const u (1:ℝ)).div (c1.mul c2) (mul_pos h2 h4).ne'
  have proj : HasDerivAt D ((L u)*((1+3*u^2)/2)) u := by
    convert dd using 1
    · rfl
    · simp only [Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,id_eq]; unfold L J; field_simp [h2.ne',h4.ne'] <;> ring
  have hdp := (by simpa only [invval] using proj : HasDerivAt D _ (inv (T u))).comp (T u) iv
  have eD : E =ᶠ[𝓝 (T u)] (fun t => D (inv t)) := by
    have hcont : ContinuousAt (fun t => |inv t|) (T u) := paramIso.symm.continuous.continuousAt.abs
    have bd : |inv (T u)| < 2/5 := by rw [invval]; exact hb
    filter_upwards [hcont.eventually_lt_const bd] with t ht
    simpa only [show T (inv t)=t from paramIso.apply_symm_apply t] using envelope_param ht.le
  have derivEq : L u*((1+3*u^2)/2)*((1+3*u^2)/2)⁻¹ = L u := by
    have nz : ((1+3*u^2)/2) ≠ 0 := by positivity
    field_simp
  rw [derivEq] at hdp
  exact hdp.congr_of_eventuallyEq eD

end
end QStrip.RealSupport
