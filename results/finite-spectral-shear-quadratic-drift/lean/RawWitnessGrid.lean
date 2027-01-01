import RawInstrument
noncomputable section
namespace RawSection
open PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC
open scoped BigOperators
theorem conjugate_cis (t : ℝ) : star (cis t)=cis (-t) := by
  rw [cis_euler,cis_euler,Real.cos_neg,Real.sin_neg]
  simp only [star_add,star_mul,Complex.star_def,Complex.conj_ofReal,Complex.conj_I, Complex.ofReal_neg]
  ring

/- One algebraic classification covers all spatial support, DC, and all dark
frequencies. Its carrier has no unknown e, q, x in it. -/
set_option maxHeartbeats 1600000 in
theorem grid_center (S B q w v : ℝ) (m c : Mode) (l : ℤ) (hc : hardware c) :
    expectBase S m l * absolute v (fun _ => w) 0 m *
        cis (cross m c*q - B*parallel m c) =
    trueCenter v q w (cis (-S-B*parallel (orient m) c)) (constant m l) (decomp m l c) := by
  classical
  have hh : m=(0,0) ∨ m=e1 ∨ m=e2 ∨ m=(-1,0) ∨ m=(0,-1) ∨
      (m≠(0,0) ∧ m≠e1 ∧ m≠e2 ∧ m≠(-1,0) ∧ m≠(0,-1)) := by tauto
  have c0 : cis 0=1 := by simp [cis]
  have co (x : ℝ) : (starRingEnd ℂ) (cis x) = cis (-x) := conjugate_cis _
  rcases hh with rfl|rfl|rfl|rfl|rfl|h
  rotate_left 5
  · obtain ⟨hz,ha,hb,hd,hk⟩ := h
    have hp : m∉axes := by simpa [axes,e1,e2] using (show m≠e1 ∧ m≠e2 from ⟨ha,hb⟩)
    have hnot (h : negm m=e1 ∨ negm m=e2) : False := by
      rcases m with ⟨i,j⟩; rcases h with h|h <;> simp [negm,e1,e2] at h
      · obtain ⟨hi,hj⟩ := h
        exact hd (Prod.ext (by dsimp; omega) (by dsimp; omega))
      · obtain ⟨hi,hj⟩ := h
        exact hk (Prod.ext (by dsimp; omega) (by dsimp; omega))
    have hm : negm m∉axes := by simpa [axes,e1,e2] using hnot
    change m≠(1,0) at ha
    change m≠(0,1) at hb
    simp [expectBase,absolute,constant,decomp,trueCenter,hz,hz.symm,Ne.symm ha,Ne.symm hb,Ne.symm hd,Ne.symm hk,hp,hm,
      ite_self]
  all_goals
    rcases hc with rfl|rfl|rfl <;> by_cases hl : l=0 <;>
      norm_num [expectBase,absolute,cross,parallel,orient,negm,e1,e2,constant,decomp,trueCenter,axes,hl,
        sub_eq_add_neg,cis_add,conjugate_cis,co,c0,neg_add_rev,Complex.star_def] <;> push_cast <;> ring


theorem actual_world_center (u : ℕ→ℤ) (a0 T v a b d x : ℝ) (p : ℤ) (e : ℕ→ℝ)
    (hT : 0<T) (hp : 0<p) (j : ℕ) (m c : Mode) (l : ℤ) (hl : line l) (hc : hardware c) :
    actualS u (starDevice a0 (x/(2*T*p))) (specDrift v a b d e) T p j m l c =
    trueCenter v (pol a b d j-enc u x j) (e j) (carrier u a0 T p j m c) (constant m l) (decomp m l c) := by
  have hn : narrow (starDevice a0 (x/(2*T*p))) l := star_narrow l hl
  have hj : 0<(starDevice a0 (x/(2*T*p))).J := by change (0:ℕ)<3; decide
  have den : (2*T*(p:ℝ))≠0 := by positivity
  rw [actualS,physical_factor _ _ _ _ _ _ _ _ hj hn,all_star_base _ _ _ _ _ _ hl,spec_phase,spec_target]
  have phaseeq :
    cross m c * pol a b d j - (j:ℝ)*(sign j:ℝ)*(2*T*((sign j*u j*p:ℤ):ℝ)*
      (a0*parallel m c+x/(2*T*p)*cross m c)) =
    cross m c*(pol a b d j-enc u x j) - ((j:ℝ)*(u j:ℝ)*(2*T*p*a0))*parallel m c := by
    rcases (show sign j=1 ∨ sign j= -1 by unfold sign; split <;> simp) with h|h <;>
      simp only [h,enc,Int.cast_mul,Int.cast_one,Int.cast_neg] <;> field_simp <;> ring
  rw [phaseeq]
  exact grid_center ((j:ℝ)*T*a0) ((j:ℝ)*(u j:ℝ)*(2*T*p*a0)) (pol a b d j-enc u x j) (e j) v m c l hc
end RawSection
