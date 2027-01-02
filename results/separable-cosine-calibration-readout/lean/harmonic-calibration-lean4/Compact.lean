import Cross
import Mathlib.Topology.Order.Compact
namespace BandCal
noncomputable section
open Set

def circlePoint (θ : ℝ) : ℝ×ℝ := (Real.cos θ,Real.sin θ)
def angularSet {I : Type*} (x : I → ℝ) : Set (ℝ×ℝ) := Set.range (fun i => circlePoint (x i))
def proj (a : ℝ) (v : ℝ×ℝ) := v.1*Real.cos a + v.2*Real.sin a
def upper (K : Set (ℝ×ℝ)) (a : ℝ) := sSup (proj a '' K)
def lower (K : Set (ℝ×ℝ)) (a : ℝ) := sInf (proj a '' K)
def halfspread (K : Set (ℝ×ℝ)) (a : ℝ) := (upper K a - lower K a)/2
def compactGamma (K : Set (ℝ×ℝ)) : ℝ := sInf (halfspread K '' Set.Icc (-Real.pi) Real.pi)

theorem proj_circle (a t : ℝ) : proj a (circlePoint t) = Real.cos (t-a) := by
  simp [proj,circlePoint,Real.cos_sub]

theorem proj_cont : Continuous (Function.uncurry proj) := by
  change Continuous fun t : ℝ × (ℝ×ℝ) => t.2.1*Real.cos t.1 + t.2.2*Real.sin t.1
  fun_prop

theorem compact_extrema {I : Type*} [Nonempty I] (x : I → ℝ)
    (hc : IsCompact (angularSet x)) (a : ℝ) :
    (∃ i : I, upper (angularSet x) a = Real.cos (x i-a) ∧
      ∀ t, Real.cos (x t-a) ≤ upper (angularSet x) a) ∧
    (∃ j : I, lower (angularSet x) a = Real.cos (x j-a) ∧
      ∀ t, lower (angularSet x) a ≤ Real.cos (x t-a)) := by
  have hne : (angularSet x).Nonempty := Set.range_nonempty _
  have hcont : Continuous (proj a) := by
    exact (continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)
  obtain ⟨u,hu,he,hi⟩ := hc.exists_sSup_image_eq_and_ge (f:=proj a) hne hcont.continuousOn
  obtain ⟨v,hv,hf,hj⟩ := hc.exists_sInf_image_eq_and_le (f:=proj a) hne hcont.continuousOn
  change u ∈ Set.range (fun i : I => circlePoint (x i)) at hu
  change v ∈ Set.range (fun i : I => circlePoint (x i)) at hv
  obtain ⟨i,hiu⟩ := hu
  obtain ⟨j,hjv⟩ := hv
  have mem (t : I) : circlePoint (x t) ∈ angularSet x := ⟨t,rfl⟩
  change upper (angularSet x) a = proj a u at he
  change lower (angularSet x) a = proj a v at hf
  constructor
  · refine ⟨i,?_,?_⟩
    · rw [he,←hiu,proj_circle]
    · intro t
      rw [he,←proj_circle a (x t)]
      exact hi (circlePoint (x t)) (mem t)
  · refine ⟨j,?_,?_⟩
    · rw [hf,←hjv,proj_circle]
    · intro t
      rw [hf,←proj_circle a (x t)]
      exact hj (circlePoint (x t)) (mem t)

theorem reduce_phase (u : ℝ) : ∃ a ∈ Set.Icc (-Real.pi) Real.pi,
    ∀ t : ℝ, Real.cos (t-a)=Real.cos (t-u) := by
  let v := u/(2*Real.pi)
  let k := round v
  refine ⟨u-(k:ℝ)*(2*Real.pi),?_,?_⟩
  · have h := mul_le_mul_of_nonneg_right (abs_sub_round v) (by linarith [Real.pi_pos] : 0 ≤ 2*Real.pi)
    have he : u-(k:ℝ)*(2*Real.pi)=(v-(k:ℝ))*(2*Real.pi) := by
      dsimp [v,k]; field_simp
    change -_ ≤ _ ∧ _ ≤ _
    apply abs_le.mp
    rw [he,abs_mul,abs_of_pos (by linarith [Real.pi_pos] : 0<2*Real.pi)]
    dsimp [k]; linarith
  · intro t
    rw [show t-(u-(k:ℝ)*(2*Real.pi))=t-u+(k:ℝ)*(2*Real.pi) by ring,Real.cos_add_int_mul_two_pi]

/-- Compactness concerns the actual subset of the circle, not a continuous
choice of lifted angle coordinates for that subset. -/
theorem compact_width {I : Type*} [Nonempty I] (x : I → ℝ) (hc : IsCompact (angularSet x)) :
    Width x (compactGamma (angularSet x)) := by
  let K := angularSet x
  have hcont : Continuous (halfspread K) :=
    ((hc.continuous_sSup proj_cont).sub (hc.continuous_sInf proj_cont)).div_const 2
  have hne : (Icc (-Real.pi) Real.pi).Nonempty := ⟨0,by constructor <;> linarith [Real.pi_pos]⟩
  obtain ⟨a,ha,he,hmin⟩ := isCompact_Icc.exists_sInf_image_eq_and_le hne hcont.continuousOn
  change compactGamma K = halfspread K a at he
  obtain ⟨⟨i,hi,hi'⟩,⟨j,hj,hj'⟩⟩ := compact_extrema x hc a
  change ∀ t, Real.cos (x t-a) ≤ upper K a at hi'
  change ∀ t, lower K a ≤ Real.cos (x t-a) at hj'
  have H : lower K a ≤ upper K a := (hj' i).trans (hi' i)
  refine ⟨by rw [he]; dsimp [halfspread]; linarith,?_,?_⟩
  · intro v
    obtain ⟨w,hw,hw'⟩ := reduce_phase v
    obtain ⟨⟨s,hs,_⟩,⟨t,ht,_⟩⟩ := compact_extrema x hc w
    refine ⟨s,t,?_⟩
    rw [←hw',←hw',←hs,←ht,he]
    have hm := hmin w hw
    dsimp [halfspread] at hm ⊢
    change _ ≤ upper K w-lower K w
    linarith
  · refine ⟨a,(upper K a+lower K a)/2,fun t => ?_⟩
    rw [he,abs_le]; dsimp [halfspread]
    constructor <;> linarith [hi' t,hj' t]

theorem compact_grid_threshold {I : Type*} [Nonempty I] (x : I → ℝ)
    (hc : IsCompact (angularSet x)) {p q η : ℝ}
    (hq : 1/2 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) (hη : 0 ≤ η) :
    gridAmb x p q η ↔ compactGamma (angularSet x) * thres p q ≤ η :=
  grid_threshold (compact_width x hc) hq hqp hp hη

end
end BandCal
