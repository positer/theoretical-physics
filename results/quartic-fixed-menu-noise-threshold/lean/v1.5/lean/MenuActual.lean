import ZLocal
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
open SACQHardware Filter Set
open scoped Topology
namespace SACQTwoRead.ZLocal.Menu

/-- Least upper bound over all actual interval-bounded quartic diagnostics, not an abstract envelope. -/
def envelope (t : ℝ) := sSup (Set.range fun p : Probe => |slope p t|)
def beta (v : ℝ) := 4*v / K v

theorem envelope_arc {v : ℝ} (lv : 0≤v) (hv : v≤2/5) :
    envelope (T v) = D v := (attainedSupport lv hv).csSup_eq

theorem signed_le_contact {v : ℝ} (lv : 0≤v) (hv : v≤2/5) (p : Probe)
    {σ : ℝ} (hs : σ=1 ∨ σ= -1) : σ*slope p (T v) ≤ D v := by
  have h := abs_le.mp (abs_slope_le lv hv p)
  rcases hs with rfl|rfl <;> linarith

theorem actual_line_eq (v t : ℝ) (lv : 0≤v) (hv : v≤2/5) :
    slope (probe v lv hv) t = D v + beta v*(t-T v) := by
  rw [←extremalAt v lv hv]
  rw [tangentAt,tangentAt]
  unfold beta
  ring

/-- Global in evaluation position. Arbitrary probes include all lower-degree coefficients;
no replacement by a relaxed class of affine minorants. -/
theorem replace_equal_slope {v σ : ℝ} (lv : 0≤v) (hv : v≤2/5) (p : Probe)
    (hs : σ=1 ∨ σ= -1) (he : σ*p.A/2 = beta v) (t : ℝ) :
    σ*slope p t ≤ slope (probe v lv hv) t := by
  rw [actual_line_eq,←he]
  have eq : σ*slope p t=σ*slope p (T v) + σ*p.A/2*(t-T v) := by unfold slope; ring
  rw [eq]
  linarith only [signed_le_contact lv hv p hs]

theorem interior_slope_covered {a b σ : ℝ} (la : 0≤a) (ab : a≤b) (hb : b≤2/5)
    (p : Probe) (hs : σ=1 ∨ σ= -1) (lo : beta a ≤ σ*p.A/2) (hi : σ*p.A/2≤ beta b) :
    ∃ v ∈ Set.Icc a b, ∃ (lv : 0≤v) (hv : v≤2/5),
      beta v=σ*p.A/2 ∧ ∀ t : ℝ, σ*slope p t ≤ slope (probe v lv hv) t := by
  have kc : Continuous K := by unfold K; fun_prop
  have bc : ContinuousOn beta (Set.Icc a b) := by
    unfold beta
    have num : Continuous (fun v : ℝ => 4*v) := continuous_const.mul continuous_id
    exact num.continuousOn.div kc.continuousOn (fun v h => (kpos (la.trans h.1) (h.2.trans hb)).ne')
  obtain ⟨v,mem,e⟩ := intermediate_value_Icc ab bc (show σ*p.A/2∈ Set.Icc (beta a) (beta b) from ⟨lo,hi⟩)
  exact ⟨v,mem,la.trans mem.1,mem.2.trans hb,e,fun t => replace_equal_slope (la.trans mem.1) (mem.2.trans hb) p hs e.symm t⟩


/-- Every affine read curve is controlled globally by its values at two actual support nodes,
so the ordinary real supremum is well-defined even off the local analytic arc. -/
theorem actual_bdd (t : ℝ) : BddAbove (Set.range fun p : Probe => |slope p t|) := by
  let a : ℝ := t/(29/125)
  refine ⟨|1-a| *D 0 + |a| *D (2/5), ?_⟩
  rintro y ⟨p,rfl⟩
  have he : slope p t=(1-a)*slope p (T 0)+a*slope p (T (2/5)) := by
    dsimp [a,slope,T]; ring
  change |slope p t| ≤ _
  rw [he]
  calc
   _ ≤ |(1-a)*slope p (T 0)| + |a*slope p (T (2/5))| := abs_add_le _ _
   _ ≤ _ := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (abs_slope_le (by norm_num) (by norm_num) p) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (abs_slope_le (by norm_num) (by norm_num) p) (abs_nonneg _))

theorem signed_le_envelope (p : Probe) {σ : ℝ} (hs : σ=1 ∨ σ= -1) (t : ℝ) :
    σ*slope p t ≤ envelope t := by
  have h : |slope p t| ≤ envelope t := le_csSup (actual_bdd t) ⟨p,rfl⟩
  have ha := abs_le.mp h
  rcases hs with rfl|rfl <;> linarith

#print axioms envelope
#print axioms beta
#print axioms envelope_arc
#print axioms signed_le_contact
#print axioms actual_line_eq
#print axioms replace_equal_slope
#print axioms interior_slope_covered
#print axioms actual_bdd
#print axioms signed_le_envelope
end SACQTwoRead.ZLocal.Menu
