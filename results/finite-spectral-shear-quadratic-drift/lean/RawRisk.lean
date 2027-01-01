import RawWitnessGrid
import SwitchLower
noncomputable section
namespace RawSection
open PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC
open scoped BigOperators
theorem central_world (u : ℕ→ℤ) (T a0 v η a b d x : ℝ) (p : ℤ) (e : ℕ→ℝ)
    (hT : 0<T) (hp : 0<p) (ha0 : Real.pi/(4*T*p)<a0)
    (he : 0≤η) (hlt : η<v) (hx : |x|≤Real.pi/2) (hg : Good e (2*Real.arcsin (η/v))) :
    RawFeasible u T v η p (sectionY u a0 T v η p (obsS u a b d x e)) x := by
  let off := x/(2*T*p)
  have hpr : 0<(p:ℝ) := by exact_mod_cast hp
  have den : (2*T*(p:ℝ))≠0 := by positivity
  have hm := star_metric hT hpr ha0 hx
  have hv : 0<v := lt_of_le_of_lt he hlt
  refine ⟨Bool,starDevice a0 off,specDrift v a b d e,?_,hm.2,rfl,?_,?_,?_,?_⟩
  · change 0<a0; exact lt_of_le_of_lt (abs_nonneg _) hm.1
  · intro j m l c; change absolute v e j m≠0; unfold absolute; split_ifs <;> simp [ne_of_gt hv]
  · rw [spec_target]; simp [e1,e2,parallel,cross,off]; field_simp
  · intro m hm l hl c hc
    have hb : l∈({1,-1}:Finset ℤ) := by rcases hl with rfl|rfl <;> decide
    refine ⟨six_narrow l hb,?_,⟨0,0,0,spec_gain _ _ _ _ _ m c l hv⟩,?_⟩
    · intro j _; rw [star_base_bright a0 off T j m hm l hb]; simp
    · intro j _
      rw [bright_carrier u a0 off T v a b d e p m hm l hb c j,
        bright_carrier u a0 off T v a b d e p m hm l hb (0,0) j]
      simp [norm_mul,Real.norm_eq_abs,abs_of_pos hv]
  · intro j m l c
    rw [actual_world_center u a0 T v a b d x p e hT hp j m c l l.property c.property]
    have h := full_fibre_disk (I:=Unit) v η (pol a b d j-enc u x j) (e j) he hlt
      (hg j (by omega)) (fun _ => carrier u a0 T p j m c)
      (fun _ => constant m l) (fun _ => cis_norm _) (fun _ => decomp m l c) ()
    exact h

/-- Single section uniform in z. A physical world may choose a valid
positive metric representative separately for each reduced parameter tuple. -/
theorem common_world (u : ℕ→ℤ) (hu : binary u) (T a0 v η a b d x : ℝ) (p : ℤ) (e : ℕ→ℝ)
    (hT : 0<T) (hp : 0<p) (ha0 : Real.pi/(4*T*p)<a0)
    (he : 0≤η) (hlt : η<v) (hg : Good e (2*Real.arcsin (η/v))) :
    ∃ k : ℤ, RawFeasible u T v η p (sectionY u a0 T v η p (obsS u a b d x e)) (x+k*Real.pi) := by
  obtain ⟨k,hk⟩ := circle_rep x
  refine ⟨k,?_⟩
  have eqz : obsS u a (b+k*Real.pi) d (x+k*Real.pi) e=obsS u a b d x e := by
    funext j; exact rep_phasor u hu a b d x (e j) k j
  rw [←eqz]
  exact central_world u T a0 v η a (b+k*Real.pi) d (x+k*Real.pi) p e hT hp ha0 he hlt hk hg

/-- Exact equality of attainable radii for a single circular off-diagonal
target, for every binary schedule and all permitted noise levels. -/
theorem exact_full_iff (u : ℕ→ℤ) (hu : binary u) (T v η : ℝ) (p : ℤ) (r : ℝ)
    (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v) :
    FullCan u T v η p r ↔ CanS u (2*Real.arcsin (η/v)) r := by
  refine ⟨?_,full_can_upper u T v η p r he hlt⟩
  rintro ⟨E,hE⟩
  let a0 := Real.pi/(4*T*p)+1
  have ha0 : Real.pi/(4*T*p)<a0 := by dsimp [a0]; linarith
  refine ⟨fun z => E (sectionY u a0 T v η p z),?_⟩
  intro a b d x e hg
  obtain ⟨k,h⟩ := common_world u hu T a0 v η a b d x p e hT hp ha0 he hlt hg
  exact (circle_shift_near _ _ _ k).1 (hE _ _ h)
theorem raw_exact_small (n : Bool) (T v η : ℝ) (p : ℤ) (r : ℝ)
    (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v)
    (hs : (if n then 30 else 18)*(2*Real.arcsin (η/v))<Real.pi) :
    FullCan (code n) T v η p r ↔ amp n (2*Real.arcsin (η/v))≤r := by
  have bin : binary (code n) := by intro j; unfold SwitchLC.code; split <;> simp <;> omega
  rw [exact_full_iff _ bin _ _ _ _ _ hT hp he hlt,same_codes]
  have hn : 0≤Real.arcsin (η/v) := Real.arcsin_nonneg.mpr (div_nonneg he (he.trans hlt.le))
  exact exact_small n _ r (by linarith) hs

theorem raw_jump_lower (T v η : ℝ) (p : ℤ) (r : ℝ)
    (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v)
    (hs : Real.pi/30≤2*Real.arcsin (η/v)) (hf : FullCan (code true) T v η p r) : Real.pi/5≤r := by
  have bin : binary (code true) := by intro j; unfold SwitchLC.code; split <;> simp <;> omega
  exact jump_lower hs ((same_codes ..).1 ((exact_full_iff _ bin _ _ _ _ _ hT hp he hlt).1 hf))
end RawSection
