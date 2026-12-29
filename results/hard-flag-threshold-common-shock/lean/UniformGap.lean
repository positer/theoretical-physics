import GraphLaw
import Decoder
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace ARM05.Rect
noncomputable section
open Classical ARM05.Physical ARM05.Slices
variable {V E E' : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype E'] [DecidableEq E']

theorem cut_interval {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1/2) :
    cut.real (Ioo a b) = 2*(b-a) := by
  have hs : Ioo a b ∩ Ioo (0:ℝ) (1/2) = Ioo a b := by
    apply Set.inter_eq_left.mpr
    exact fun _ ht => ⟨ha.trans_lt ht.1,ht.2.trans_le hb⟩
  unfold Measure.real cut
  rw [Measure.smul_apply,Measure.restrict_apply measurableSet_Ioo,hs,Real.volume_Ioo]
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private def box (A : Finset V) (a b : ℝ) : Set (V → ℝ) := (A:Set V).pi (fun _ => Ioo a b)
private theorem box_meas (A : Finset V) (a b : ℝ) : MeasurableSet (box A a b) :=
  MeasurableSet.pi A.countable_toSet (fun _ _ => measurableSet_Ioo)
theorem box_volume (A : Finset V) {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1/2) :
    (Measure.pi (fun _ : V => cut)).real (box A a b) = (2*(b-a))^A.card := by
  rw [measureReal_def, box, Measure.pi_pi_finset, ENNReal.toReal_prod, ←Finset.prod_const (s:=A)]
  exact Finset.prod_congr rfl (fun _ _ => cut_interval ha hab hb)

theorem exponent_upper (g : V → Finset E) (A : Finset V) (h : V → ℝ) (U : ℝ) (hU : 0≤U)
    (htu : ∀ i ∈ A, h i ≤ U) :
    exponent g A h ≤ ((touched g A).card : ℝ)*U := by
  have hterm (e : E) : edgePeak g A h e ≤ if e ∈ touched g A then U else 0 := by
    unfold edgePeak
    apply Finset.max'_le
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · split <;> grind
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      have hai := (Finset.mem_filter.mp hi).1
      have he := (Finset.mem_filter.mp hi).2
      have hit : e ∈ touched g A := Finset.mem_biUnion.mpr ⟨i,hai,he⟩
      simpa only [hit,ite_true] using htu i hai
  calc
    _ ≤ ∑ e, (if e ∈ touched g A then U else 0) := Finset.sum_le_sum (fun e _ => hterm e)
    _ = _ := by simp

/-- Pointwise separation on a threshold box. -/
theorem survival_box_gap (g : V → Finset E) (g' : V → Finset E') (A : Finset V) (ha : A.Nonempty)
    (proper : ∀ B : Finset V, B ⊂ A → (touched g B).card = (touched g' B).card)
    (top : (touched g A).card < (touched g' A).card)
    (D : ℕ) (deg : ∀ i, (g' i).card ≤ D)
    (ν : Measure ARM05.MarginInterval) [IsProbabilityMeasure ν] (H : ℝ → ℝ) (cal : Calibration ν H)
    {a b : ℝ} (h1 : a ∈ Ioo (0:ℝ) (1/2)) (h2 : b ∈ Ioo (0:ℝ) (1/2))
    (t : V → ℝ) (ht : t ∈ box A a b) :
    (Real.exp (-((Fintype.card V:ℝ)*D*H b)) * H a) ≤
      surv (Measure.pi (fun _ : E => ν)) A (graphY g) t -
      surv (Measure.pi (fun _ : E' => ν)) A (graphY g') t := by
  let u := exponent g A (H ∘ t)
  let v := exponent g' A (H ∘ t)
  have inside (i : V) (hi : i ∈ A) : t i ∈ Ioo (0:ℝ) (1/2) := ⟨h1.1.trans (ht i hi).1,(ht i hi).2.trans h2.2⟩
  have hm : H a ≤ A.inf' ha (H ∘ t) := Finset.le_inf' _ _ (fun i hi =>
    cal.monotone h1 (inside i hi) (ht i hi).1.le)
  have hp := cal.positive _ h1
  have ht1 : (1:ℝ) ≤ ((touched g' A).card:ℝ) - ((touched g A).card:ℝ) := by
    have hw : (touched g A).card+1 ≤ (touched g' A).card := top
    have hr : ((touched g A).card:ℝ)+1 ≤ (touched g' A).card := by exact_mod_cast hw
    linarith
  have he := triangular g g' A ha (H ∘ t) (fun i hi => (cal.positive _ (inside i hi)).le) proper
  have huv : H a ≤ v-u := by
    dsimp only [u,v]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (hp.le.trans hm)]
  have hu := exponent_upper g' A (H ∘ t) (H b) (cal.positive _ h2).le
      (fun i hi => cal.monotone (inside i hi) h2 (ht i hi).2.le)
  have hn : ((touched g' A).card:ℝ) ≤ (Fintype.card V:ℝ)*D := by
    exact_mod_cast ARM05.Est.card_touched_le g' D deg A
  have hv : v ≤ (Fintype.card V:ℝ)*D*H b := hu.trans (mul_le_mul_of_nonneg_right hn (cal.positive _ h2).le)
  rw [genuine_survival _ _ _ inside ν H cal, genuine_survival _ _ _ inside ν H cal]
  change _ ≤ Real.exp (-u) - Real.exp (-v)
  calc
    _ ≤ Real.exp (-v) * H a := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hv)) hp.le
    _ ≤ Real.exp (-v) * (Real.exp (v-u) - 1) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          linarith [Real.add_one_le_exp (v-u)]
    _ = _ := by rw [mul_sub, ←Real.exp_add]; congr 1 <;> ring_nf

/-- EXPLICIT multiplicity-gap for physical product moments. Valid even when integer
neighbors in a sequential feasible set are far apart. b and a may be selected as
functions of D. No uniformity over unknown calibrations is claimed. -/
theorem uniform_moment_gap (g : V → Finset E) (g' : V → Finset E')
    (A : Finset V) (ha : A.Nonempty) (proper : ∀ B : Finset V, B ⊂ A → (touched g B).card = (touched g' B).card)
    (top : (touched g A).card < (touched g' A).card)
    (D : ℕ) (deg : ∀ i, (g' i).card ≤ D)
    (ν : Measure ARM05.MarginInterval) [IsProbabilityMeasure ν] (H : ℝ → ℝ) (cal : Calibration ν H)
    {a b : ℝ} (h1 : a ∈ Ioo (0:ℝ) (1/2)) (h2 : b ∈ Ioo (0:ℝ) (1/2)) (hab : a < b) :
    (b-a)^A.card * (Real.exp (-((Fintype.card V:ℝ)*D*H b)) * H a) ≤
      graphMoment ν g A - graphMoment ν g' A := by
  let κ := Measure.pi (fun _ : V => cut)
  let p := surv (Measure.pi (fun _ : E => ν)) A (graphY g)
  let q := surv (Measure.pi (fun _ : E' => ν)) A (graphY g')
  let C := Real.exp (-((Fintype.card V:ℝ)*D*H b)) * H a
  have horder : ∀ᵐ t ∂κ, 0 ≤ p t - q t := by
    filter_upwards [cut_ae (V:=V)] with t ht
    have hit : ∀ i ∈ A, t i ∈ Ioo (0:ℝ) (1/2) := fun i _ => ht i
    dsimp only [q,p]; rw [genuine_survival _ _ t hit ν H cal, genuine_survival _ _ t hit ν H cal]
    apply sub_nonneg.mpr; apply Real.exp_le_exp.mpr
    have he := triangular g g' A ha (H ∘ t) (fun i _ => (cal.positive _ (ht i)).le) proper
    have hp : 0 ≤ A.inf' ha (H ∘ t) := Finset.le_inf' _ _ (fun i _ => (cal.positive _ (ht i)).le)
    have htop : ((touched g A).card:ℝ) ≤ ((touched g' A).card:ℝ) := by exact_mod_cast top.le
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htop) hp]
  have hle : (fun t => (box A a b).indicator (fun _ => C) t) ≤ᵐ[κ] (fun t => p t - q t) := by
    filter_upwards [horder] with t ht
    by_cases hb : t ∈ box A a b
    · rw [Set.indicator_of_mem hb]; exact survival_box_gap g g' A ha proper top D deg ν H cal h1 h2 t hb
    · rw [Set.indicator_of_notMem hb]; exact ht
  have ip : Integrable p κ := surv_L1 _ _ _ (graphY_meas g)
  have iq : Integrable q κ := surv_L1 _ _ _ (graphY_meas g')
  have hInt := integral_mono_ae ((integrable_const C).indicator (box_meas A a b)) (ip.sub iq) hle
  rw [integral_indicator_const C (box_meas A a b)] at hInt
  simp only [Pi.sub_apply,integral_sub ip iq] at hInt
  change κ.real (box A a b)*C ≤ (∫ t, p t ∂κ) - (∫ t, q t ∂κ) at hInt
  dsimp only [κ,p,q] at hInt
  rw [box_volume _ h1.1.le hab.le h2.2.le,layercake_moment _ _ _ (graphY_range g) (graphY_meas g),
      layercake_moment _ _ _ (graphY_range g') (graphY_meas g'),mul_pow] at hInt
  change (b-a)^A.card*C ≤ target _ _ A - target _ _ A
  apply le_of_mul_le_mul_left (a:=(2:ℝ)^A.card) _ (by positivity)
  linarith only [hInt]

#print axioms cut_interval
#print axioms box_volume
#print axioms exponent_upper
#print axioms survival_box_gap
#print axioms uniform_moment_gap
end
end ARM05.Rect
