import AdaptiveUpper

namespace BandADC

theorem minimax_equivalence {n K : ℕ} {Δ W v : ℝ} (hD : 0<Δ) (hv : 0≤v)
    (C : Policy n K→Prop)
    (lower : ∀p,C p → Admissible W p → ∀u,CleanBound Δ u p → v≤u)
    (att : ∃p,C p ∧ Admissible W p ∧ CleanBound Δ v p)
    (d R : ℝ) (hd : 0≤d) :
    ((∃p,C p ∧ Admissible W p ∧ Recover Δ d R p) ↔ d+v/2≤R) ∧
    ((∃p,C p ∧ Admissible W p ∧ BiasRecover Δ d R p) ↔ d+v/2≤R) := by
  have lb : (∃p,C p ∧ Admissible W p ∧ BiasRecover Δ d R p) → d+v/2≤R := by
    rintro ⟨p,cp,ha,hr⟩
    have hrd := bias_noise_floor hd p hr
    have hrez : BiasRecover Δ d ((R-d)+d) p := by simpa only [sub_add_cancel] using hr
    have hzero := (bias_recover_iff hD hd (sub_nonneg.mpr hrd) p).mp hrez
    have hpair := (zero_pair_iff _ _ _).mp ((decoder_iff (sub_nonneg.mpr hrd) p).mp hzero)
    have h := lower p cp ha (2*(R-d)) hpair
    linarith
  have ub : d+v/2≤R → ∃p,C p ∧ Admissible W p ∧ Recover Δ d R p := by
    intro h
    obtain ⟨p,cp,ha,hh⟩ := att
    have hrd : 0≤R-d := by linarith
    have hpair : CleanBound Δ (2*(R-d)) p := fun x y heq => by linarith [hh x y heq]
    have hzero := (decoder_iff hrd p).mpr ((zero_pair_iff _ _ _).mpr hpair)
    have hpos := (noise_recover_iff hD hd hrd p).mpr hzero
    exact ⟨p,cp,ha,by simpa only [sub_add_cancel] using hpos⟩
  have sub : (∃p,C p ∧ Admissible W p ∧ Recover Δ d R p) →
      ∃p,C p ∧ Admissible W p ∧ BiasRecover Δ d R p := by
    rintro ⟨p,cp,ha,r⟩; exact ⟨p,cp,ha,recover_to_bias r⟩
  exact ⟨⟨lb ∘ sub,ub⟩,⟨lb,sub ∘ ub⟩⟩

/-- Fixed-menu minimax theorem, for arbitrary real radius and both input-noise models. -/
theorem fixed_optimal {n K : ℕ} {Δ W : ℝ} (hD : 0<Δ) (hW : 0≤W) (hn : 0<n) (hK : 0<K)
    (d R : ℝ) (hd : 0≤d) :
    ((∃p : Policy n K, IsFixed p ∧ Admissible W p ∧ Recover Δ d R p) ↔
       d+fixedWidth Δ W K n/2≤R) ∧
    ((∃p : Policy n K, IsFixed p ∧ Admissible W p ∧ BiasRecover Δ d R p) ↔
       d+fixedWidth Δ W K n/2≤R) := by
  have hv : 0≤fixedWidth Δ W K n := (show 0≤Δ/(K:ℝ)/(n:ℝ) by positivity).trans (le_max_left ..)
  exact minimax_equivalence hD hv IsFixed (fun p c h u b => fixed_bound_lower hD hW hK hn p c h b)
    (fixed_bound_attain hD hW hK hn) d R hd

/-- Whole-batch adaptive minimax theorem. First width max(Δ/n,Δ−W), then exactly k
subsequent refinements max(w/(n+1),(w−W)/2); floor bins are unwrapped and half-open. -/
theorem adaptive_optimal {n : ℕ} {Δ W : ℝ} (hD : 0<Δ) (hW : 0≤W) (hn : 0<n)
    (k : ℕ) (d R : ℝ) (hd : 0≤d) :
    ((∃p : Policy n (k+1), Admissible W p ∧ Recover Δ d R p) ↔
       d+widths W n k (firstWidth Δ W n)/2≤R) ∧
    ((∃p : Policy n (k+1), Admissible W p ∧ BiasRecover Δ d R p) ↔
       d+widths W n k (firstWidth Δ W n)/2≤R) := by
  have hw := widths_pos (first_props hD hW hn).1 hW n k
  have hl : ∀p : Policy n (k+1),True → Admissible W p → ∀u,CleanBound Δ u p →
      widths W n k (firstWidth Δ W n)≤u := by
    intro p _ ha u hu
    obtain ⟨b,hb⟩ := feedback_flat hD hW hn p ha
    exact flat_le_bound hw hb hu
  obtain ⟨p,ha,hp⟩ := feedback_bound_attain hD hW hn k
  simpa only [true_and] using minimax_equivalence hD hw.le (fun _ => True) hl
    ⟨p,trivial,ha,hp⟩ d R hd

end BandADC

