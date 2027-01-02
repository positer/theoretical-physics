import QuarticStrip
import Mathlib.Data.Fintype.Card

namespace QStrip
noncomputable section

theorem Q_gt_one {A B : ℝ} (hb : 0<B) (hab : B<A) : 1 < Q A B := by
  have ha : 0<A := hb.trans hab
  have h : 0<1-B/A := sub_pos.mpr ((div_lt_one ha).2 hab)
  have h' : 1-B/A<1 := by linarith [div_pos hb ha]
  have hs := Real.sqrt_pos.mpr h
  have hs2 := Real.sq_sqrt h.le
  have hs1 : Real.sqrt (1-B/A)<1 := by nlinarith
  unfold Q
  apply (lt_div_iff₀ (by linarith)).2
  linarith

/-- Packing in log coordinate: no connectedness, measurability, or compactness
of the single-read coverage sets is required. -/
theorem finite_interval_cover {n : ℕ} {a b d : ℝ} (hab : a≤b)
    (S : Fin n → ℝ → Prop)
    (cover : ∀ z, a≤z → z≤b → ∃ i, S i z)
    (diam : ∀ i x y, a≤x → x≤y → y≤b → S i x → S i y → y-x≤d) :
    b-a ≤ n*d := by
  classical
  by_cases hn : n=0
  · subst n; exact (cover a le_rfl hab).elim (fun i _ => i.elim0)
  have hn' : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  let h := (b-a)/(n:ℝ)
  have hh : 0≤h := div_nonneg (sub_nonneg.mpr hab) hn'.le
  have he : (n:ℝ)*h=b-a := by dsimp [h]; field_simp
  by_contra! hbad
  have hstep : d<h := by
    change d<(b-a)/(n:ℝ); apply (lt_div_iff₀ hn').2; linarith
  let g (j : Fin (n+1)) := a+(j.val:ℝ)*h
  have hx (j : Fin (n+1)) : a≤g j ∧ g j≤b := by
    have hj : (j.val:ℝ)≤n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have h0 : 0≤(j.val:ℝ) := by positivity
    dsimp [g]
    constructor
    · linarith [mul_nonneg h0 hh]
    · linarith [mul_le_mul_of_nonneg_right hj hh]
  let f (j : Fin (n+1)) := (cover (g j) (hx j).1 (hx j).2).choose
  have hf (j : Fin (n+1)) : S (f j) (g j) := (cover (g j) (hx j).1 (hx j).2).choose_spec
  have sep {i j : Fin (n+1)} (hij : i<j) : f i ≠ f j := by
    intro e
    have hij' : (i.val:ℝ)+1≤j.val := by exact_mod_cast (Nat.succ_le_of_lt hij)
    have hd : h ≤ g j-g i := by
      dsimp [g]; nlinarith [mul_le_mul_of_nonneg_right hij' hh]
    have hj : S (f i) (g j) := e.symm ▸ hf j
    have hbnd := diam (f i) (g i) (g j) (hx i).1 (by linarith) (hx j).2 (hf i) hj
    linarith
  have inj : Function.Injective f := by
    intro i j heq
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (sep h heq)
    · exact h
    · exact False.elim (sep h heq.symm)
  have hc := Fintype.card_le_of_injective f inj
  simp at hc

theorem strip_read_diameter (p : Probe) (hp : p.Admissible)
    {A B T L U j s c : ℝ} {H : ℝ → ℝ} (hB : 0<B) (hBA : B<A) (hL : 0<L)
    (hwidth : (16/3)*(U-L)<2*c)
    (hpos : ∀ x, L≤x → x≤U → c≤H x)
    (hlow : ∀ x, L≤x → x≤U → B*x^2/2≤H x-(j+s*x))
    (hupp : ∀ x, L≤x → x≤U → |p.resp (T-x)|-(j+s*x)≤A*x^2/2)
    {x y : ℝ} (hl : L≤x) (hxy : x≤y) (hu : y≤U)
    (hc1 : H x≤|p.resp (T-x)|) (hc2 : H y≤|p.resp (T-y)|) :
    y/x ≤ Q A B := by
  have hx := hl.trans_lt' hL
  have hy := hx.trans_le hxy
  have wz : |(T-x)-(T-y)|=y-x := by
    rw [show (T-x)-(T-y)=y-x by ring,abs_of_nonneg (sub_nonneg.mpr hxy)]
  have sg := physical_common_sign p hp (hpos x hl (hxy.trans hu)) (hpos y (hl.trans hxy) hu)
    (by rw [wz]; linarith : (16/3)*|(T-x)-(T-y)|<2*c) hc1 hc2
  have hz := harmonic_mem hx hxy
  have hup := hupp (harmonic x y) (hl.trans hz.1) (hz.2.trans hu)
  have e (z : ℝ) : p.resp (T-z) = (-p.a/2)*z + (p.b+2*T*p.a)/4 := by unfold Probe.resp; ring
  have ha := le_abs_self (p.resp (T-harmonic x y))
  have hb := neg_le_abs (p.resp (T-harmonic x y))
  have lx := hlow x hl (hxy.trans hu)
  have ly := hlow y (hl.trans hxy) hu
  apply harmonic_ratio hB hBA hx hxy
  rcases sg with ⟨u,v⟩|⟨u,v⟩
  · rw [e] at u v ha hup
    apply harmonic_obstruction (m := -p.a/2-s) (k := (p.b+2*T*p.a)/4-j) hx hy <;> linarith
  · rw [e] at u v hb hup
    apply harmonic_obstruction (m := p.a/2-s) (k := -(p.b+2*T*p.a)/4-j) hx hy <;> linarith

/-- Conditional on uniform local Taylor enclosures of the true graphs and
actual finite-menu coverage, not conditional on a combinatorial menu count. -/
theorem actual_menu_log_lower {n : ℕ} (menu : Fin n → Probe) (hp : ∀ i, (menu i).Admissible)
    {A B T L U j s c : ℝ} {H : ℝ → ℝ} (hB : 0<B) (hBA : B<A) (hL : 0<L)
    (hLU : L≤U) (hwidth : (16/3)*(U-L)<2*c)
    (hpos : ∀ x, L≤x → x≤U → c≤H x)
    (hlow : ∀ x, L≤x → x≤U → B*x^2/2≤H x-(j+s*x))
    (hupp : ∀ i x, L≤x → x≤U → |(menu i).resp (T-x)|-(j+s*x)≤A*x^2/2)
    (cover : ∀ x, L≤x → x≤U → ∃ i, H x ≤ |(menu i).resp (T-x)|) :
    Real.log (U/L) / Real.log (Q A B) ≤ n := by
  have hU := hL.trans_le hLU
  have hq := Q_gt_one hB hBA
  have hlog := Real.log_pos hq
  have hl := (Real.log_le_log_iff hL hU).2 hLU
  let S (i : Fin n) (z : ℝ) := H (Real.exp z) ≤ |(menu i).resp (T-Real.exp z)|
  have hl' {z : ℝ} (h : Real.log L≤z) : L≤Real.exp z := by
    simpa [Real.exp_log hL] using Real.exp_le_exp.mpr h
  have hu' {z : ℝ} (h : z≤Real.log U) : Real.exp z≤U := by
    simpa [Real.exp_log hU] using Real.exp_le_exp.mpr h
  have cc : ∀ z, Real.log L≤z → z≤Real.log U → ∃ i, S i z := fun z hz hz' =>
    cover (Real.exp z) (hl' hz) (hu' hz')
  have db : ∀ i x y, Real.log L≤x → x≤y → y≤Real.log U → S i x → S i y →
      y-x≤Real.log (Q A B) := by
    intro i x y hx hxy hy h1 h2
    have rr := strip_read_diameter (menu i) (hp i) hB hBA hL hwidth hpos hlow (hupp i)
      (hl' hx) (Real.exp_le_exp.mpr hxy) (hu' hy) h1 h2
    rw [←Real.exp_sub] at rr
    simpa using (Real.log_le_log (Real.exp_pos _) rr)
  have r := finite_interval_cover hl S cc db
  rw [Real.log_div hU.ne' hL.ne']
  exact (div_le_iff₀ hlog).2 r

end
end QStrip
