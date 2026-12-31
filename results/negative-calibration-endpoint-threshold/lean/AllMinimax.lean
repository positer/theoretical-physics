import AllCross
namespace AllCal
open M0031 UniformTag CalLaw Set
noncomputable section
/-- For every balance of the two compact envelopes, this *actual statistical rule*
has worst regret e/D, attained at two calibration probabilities; no admissible
rule on the complete data record and calibration words can do better there. -/
theorem balanced_minimax (m : ℕ) {t : ℝ} (ht : 0≤t) (hbal : lm m t=rm m t) :
  ∃ x∈I, ∃ y∈I, 0<lm m t ∧ x<y ∧ g x<0 ∧ 0<g y ∧
    lm m t = 248832*jreg m (2*x) (test (qfun m t)) ∧
    lm m t = 248832*jreg m (2*y) (test (qfun m t)) ∧
    (∀ p∈I, 248832*jreg m (2*p) (test (qfun m t)) ≤ lm m t) ∧
    (∀ f : F m, admissible f → lm m t ≤
        max (248832*jreg m (2*x) f) (248832*jreg m (2*y) f)) := by
  obtain ⟨x,hx,hxl,hl⟩:=left_max m t
  obtain ⟨y,hy,hyr,hr⟩:=right_max m t
  have J := hbal.trans hyr
  let q := qfun m t
  have hq : ∀ c,0≤q c ∧ q c≤1 := fun c=>ramp01 t (cnt m c)
  have E (p : ℝ) (hp : p∈I) := sides q (av01 m hp.1 (by linarith [hp.2]) q hq)
  have upper (p : ℝ) (hp : p∈I) : 248832*jreg m (2*p) (test q) ≤ lm m t := by
    rw [exact_reg m p hp.1 hp.2,(E p hp).2.2]
    exact max_le ((hl p hp).trans_eq hxl.symm) ((hr p hp).trans_eq J.symm)
  have hpos : 0<lm m t := by
    have hKpos : 0<K m := by unfold K q0;positivity [(numbers m).1,(numbers m).2.1]
    have LL := lower m (test q) (admiss_test q hq)
    have u := upper 0 ⟨le_rfl,by norm_num⟩
    have v := upper (1/6) ⟨by norm_num,le_rfl⟩
    norm_num at u v
    rcases le_total (jreg m 0 (test q)) (jreg m (1/3) (test q)) with h|h
    · rw [max_eq_right h] at LL;linarith
    · rw [max_eq_left h] at LL;linarith
  have hX : g x<0 := by
    by_contra! e
    have : a x=0 := max_eq_right (by linarith)
    simp [left,L,this] at hxl;linarith
  have hY : 0<g y := by
    by_contra! e
    have : b y=0 := max_eq_right e
    simp [right,R,this] at J;linarith
  have xy : x<y := by
    by_contra! h
    rw [g_eval] at hX hY
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hx.1 hy.1)]
  have reachL : lm m t=248832*jreg m (2*x) (test q) := by
    apply le_antisymm _ (upper x hx)
    rw [exact_reg m x hx.1 hx.2]; exact hxl.le.trans (E x hx).1
  have reachR : lm m t=248832*jreg m (2*y) (test q) := by
    apply le_antisymm _ (upper y hy)
    rw [exact_reg m y hy.1 hy.2]; exact J.le.trans (E y hy).2.1
  refine ⟨x,hx,y,hy,hpos,xy,hX,hY,reachL,reachR,upper,?_⟩
  intro f hf
  let v := lowRule f
  have hv : ∀ c, 0≤v c ∧ v c≤1 := fun c=>low01 _ (hf c)
  have lo := active_compare hx hy ht hpos hxl J v hv
  have F (z : ℝ) (hz : z∈I) := sides v (av01 m hz.1 (by linarith [hz.2]) v hv)
  exact lo.trans <| max_le_max ((F x hx).1.trans (universal_dom m x hx.1 hx.2 f hf))
    ((F y hy).2.1.trans (universal_dom m y hy.1 hy.2 f hf))

/-- Full all-calibration-count threshold minimax theorem, not just a finite
enumeration, nor a statement about the reduced Bernoulli experiment alone. -/
theorem actual_all_m (m : ℕ) :
  ∃ t∈Icc (0:ℝ) (m+1), ∃ x∈I, ∃ y∈I,
    admissible (test (qfun m t)) ∧ 0<lm m t ∧ lm m t=rm m t ∧
    x<y ∧ g x<0 ∧ 0<g y ∧
    lm m t = 248832*jreg m (2*x) (test (qfun m t)) ∧
    lm m t = 248832*jreg m (2*y) (test (qfun m t)) ∧
    (∀ p∈I, 248832*jreg m (2*p) (test (qfun m t)) ≤ lm m t) ∧
    (∀ f : F m, admissible f → lm m t ≤
       max (248832*jreg m (2*x) f) (248832*jreg m (2*y) f)) := by
  obtain ⟨t,ht,eq⟩:=crossing m
  obtain ⟨x,hx,y,hy,pos,xy,hs,he,hl,hr,up,dn⟩:=balanced_minimax m ht.1 eq
  exact ⟨t,ht,x,hx,y,hy,admiss_test _ (fun c=>ramp01 _ _),pos,eq,xy,hs,he,hl,hr,up,dn⟩
end
end AllCal
