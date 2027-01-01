import SwitchPhysical
noncomputable section
namespace RawSection
open SwitchLC QuadLC PhaseLC RetainedLC SignedLC ClockLC PulseLC

/-- True five-frame raw data imply a feasible observation in the *old reduced*
model at precisely twice the single disk half-angle. No small-noise code
threshold, unwrapping prior, or chosen phase decoder is used. -/
theorem physical_reduction {A : Type*} (n : Bool) (P : Device A) (D : QuadLC.Drift)
    (T : ℝ) (p : ℤ) (m : Mode) (l : ℤ) (c : Mode) (hj : 0<P.J) (hn : narrow P l)
    (vis : ∀ j≤4, bg P T j m l ≠ 0) (a b d : ℝ) (law : relLaw D m l c a b d)
    (Y : Measured) (v η : ℝ) (he : 0≤η) (hlt : η<v)
    (br : bright (actual n P D T p) m l c v) (no : noise (actual n P D T p) Y m l c η) :
    ∃ A₀ A₁ A₂ e, Good e (2*Real.arcsin (η/v)) ∧
    (fun j : Fin 5 => R Y m l c j) =
      obs n A₀ A₁ A₂ (2*T*(p:ℝ)*H P m l c) e := by
  obtain ⟨e,E⟩ := shared_lifts _ Y m l c v η he hlt br no
  refine ⟨a+deltaPhase D.o D.α m l c,b+deltaPhase D.v D.ω m l c,
    d+deltaPhase D.acc D.β m l c,e,fun j hj4 => (E j hj4).1,?_⟩
  funext j
  have j4 : (j:ℕ)≤4 := by omega
  rw [(E j j4).2,true_phase n P D T p j j4 m l c hj hn (vis j j4) a b d law,←cis_add]
  rfl

/-- Every reduced decoder/attainable radius lifts to a full-record decoder
through the same hardware/reference pair, uniformly for every admissible world.
The outside estimator does not receive device, gain, drift or target parameters. -/
theorem attainable_raw_upper (n : Bool) (m : Mode) (l : ℤ) (c : Mode)
    (v η r : ℝ) (he : 0≤η) (hlt : η<v) (can : Can n (2*Real.arcsin (η/v)) r) :
    ∃ F : (Fin 5 → Table) → ℝ, ∀ (P : Device Bool) (D : QuadLC.Drift)
      (T : ℝ) (p : ℤ) (a b d : ℝ) (Y : Measured),
      0<P.J → narrow P l → (∀ j≤4, bg P T j m l ≠ 0) → relLaw D m l c a b d →
      bright (actual n P D T p) m l c v → noise (actual n P D T p) Y m l c η →
      Near (F (fun j => Y j)) (2*T*(p:ℝ)*H P m l c) r := by
  obtain ⟨F,hF⟩ := can
  refine ⟨fun y => F (fun j => unit (y j m l c / y j m l (0,0))),?_⟩
  intro P D T p a b d Y hj hn vis law br no
  obtain ⟨aa,bb,dd,e,hg,hy⟩ := physical_reduction n P D T p m l c hj hn vis a b d law Y v η he hlt br no
  change Near (F (fun j : Fin 5 => R Y m l c j)) _ _
  rw [hy]
  exact hF aa bb dd _ e hg
end RawSection
