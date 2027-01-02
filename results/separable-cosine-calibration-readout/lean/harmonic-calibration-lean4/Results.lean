import Compact
import Examples
import Calibration
namespace BandCal
noncomputable section

theorem compact_grid_decoder {I : Type*} [Nonempty I] (x : I → ℝ)
    (hc : IsCompact (angularSet x)) {p q η : ℝ}
    (hq : 1/2 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) (hη : 0 ≤ η) :
    (∃ D : (I×I → ℝ) → Bool, (∀ z, gridCompatible x p η z → D z=true) ∧
      (∀ z, gridCompatible x q η z → D z=false)) ↔ η < compactGamma (angularSet x)*thres p q :=
  grid_decoder (compact_width x hc) hq hqp hp hη

theorem compact_cross_decoder {I : Type*} [Nonempty I] (x : I → ℝ)
    (hc : IsCompact (angularSet x)) (a : I) {p q η : ℝ}
    (hq : 1/2 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) (hη : 0 ≤ η) :
    (∃ D : (crossDomain a → ℝ) → Bool, (∀ z, crossCompatible x a p η z → D z=true) ∧
      (∀ z, crossCompatible x a q η z → D z=false)) ↔ η < compactGamma (angularSet x)*(p-q)/2 :=
  cross_decoder a (compact_width x hc) hq hqp hp hη

theorem regular_cross_threshold {N : ℕ} (hN : 2 ≤ N) (a : Fin N) {p q η : ℝ}
    (hq : 1/2 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) (hη : 0 ≤ η) :
    crossAmb (gridPoint N) a p q η ↔ gamma N*(p-q)/2 ≤ η :=
  cross_threshold a (regular_width hN) hq hqp hp hη

theorem width_unique {I : Type*} {x : I → ℝ} {γ δ : ℝ} (h : Width x γ) (k : Width x δ) :
    γ=δ := by
  suffices ∀ {u v : ℝ}, Width x u → Width x v → u ≤ v from le_antisymm (this h k) (this k h)
  intro u v g d
  obtain ⟨a,b,hb⟩ := d.fit
  obtain ⟨i,j,hij⟩ := g.spread a
  linarith [(abs_le.mp (hb i)).2,(abs_le.mp (hb j)).1]

theorem regular_gamma_actual {N : ℕ} (hN : 2 ≤ N) :
    compactGamma (angularSet (gridPoint N))=gamma N := by
  let _ : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  exact width_unique (compact_width _ (Set.finite_range _).isCompact) (regular_width hN)

theorem full_width : Width (fun x : ℝ => x) 1 := by
  refine ⟨zero_le_one, ?_, ?_⟩
  · intro a
    exact ⟨a,a+Real.pi,by simp; norm_num⟩
  · exact ⟨0,0,fun i => by simp [abs_le,Real.neg_one_le_cos,Real.cos_le_one]⟩

theorem full_gamma_actual : compactGamma (angularSet (fun x : ℝ => x)) = 1 := by
  have edge : angularSet (fun x : ℝ => x) = circlePoint '' Set.Icc (-Real.pi) Real.pi := by
    ext z
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨a,ha,h⟩ := reduce_phase u
      refine ⟨a,ha,Prod.ext ?_ ?_⟩
      · simpa [circlePoint] using h 0
      · simpa [circlePoint,Real.cos_sub] using h (Real.pi/2)
    · rintro ⟨u,_,rfl⟩
      exact ⟨u,rfl⟩
  have hc : Continuous circlePoint := Real.continuous_cos.prodMk Real.continuous_sin
  have hk : IsCompact (angularSet (fun x : ℝ => x)) := edge ▸ isCompact_Icc.image hc
  exact width_unique (compact_width _ hk) full_width

theorem example_full : thres (3/4) (2/3)=1/17 := by norm_num [thres]
theorem example_four : gamma 4 * thres (3/4) (2/3)=1/(17*Real.sqrt 2) := by
  norm_num [gamma,step,thres,Real.cos_pi_div_four]
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
end
end BandCal
