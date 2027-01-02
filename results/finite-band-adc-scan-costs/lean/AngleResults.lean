import Angles
namespace BandADC

/-- With an arbitrary known band minimum m, add m to the programmable offset and sample
the normalized band E−m. The identity is exact on every real input, before or after flooring. -/
def shiftOffsets {A : Type*} (s : ℝ) {n k : ℕ} : AnglePolicy A n k→AnglePolicy A n k
  | .done => .done
  | .step c a t => .step (c+s) a (fun z => shiftOffsets s (t z))

theorem normalize_run {A : Type*} {n k : ℕ} (E : A→ℝ) (m Δ θ : ℝ)
    (p : AnglePolicy A n k) (e : Errors n k) :
    run Δ θ (anglesToLevels (fun a => E a-m) (shiftOffsets m p)) e =
    run Δ θ (anglesToLevels E p) e := by
  induction p with
  | done => rfl
  | @step k c a t ih =>
    have hr : raw Δ θ (c+m) (fun i => E (a i)-m) (e 0) = raw Δ θ c (fun i => E (a i)) (e 0) := by
      funext i; unfold raw; congr 2; ring
    change Fin.cons _ _ = Fin.cons _ _
    simp only [hr]
    rw [ih]

theorem angle_fixed_optimal {A : Type*} (E : A→ℝ) {n K : ℕ} {Δ W : ℝ}
    (onto : Set.Icc 0 W ⊆ Set.range E) (rangeOK : ∀x,E x∈Set.Icc 0 W)
    (hD : 0<Δ) (hW : 0≤W) (hn : 0<n) (hK : 0<K) (d R : ℝ) (hd : 0≤d) :
    ((∃(c : Fin K→ℝ) (a : Fin K→Fin n→A),
      Recover Δ d R (anglesToLevels E (fixedAngles K c a))) ↔ d+fixedWidth Δ W K n/2≤R) ∧
    ((∃(c : Fin K→ℝ) (a : Fin K→Fin n→A),
      BiasRecover Δ d R (anglesToLevels E (fixedAngles K c a))) ↔ d+fixedWidth Δ W K n/2≤R) :=
  ⟨(fixed_lift_iff E onto rangeOK _).trans (fixed_optimal hD hW hn hK d R hd).1,
   (fixed_lift_iff E onto rangeOK _).trans (fixed_optimal hD hW hn hK d R hd).2⟩

theorem angle_adaptive_optimal {A : Type*} (E : A→ℝ) {n : ℕ} {Δ W : ℝ}
    (onto : Set.Icc 0 W ⊆ Set.range E) (rangeOK : ∀x,E x∈Set.Icc 0 W)
    (hD : 0<Δ) (hW : 0≤W) (hn : 0<n) (k : ℕ) (d R : ℝ) (hd : 0≤d) :
    ((∃p : AnglePolicy A n (k+1), Recover Δ d R (anglesToLevels E p)) ↔
        d+widths W n k (firstWidth Δ W n)/2≤R) ∧
    ((∃p : AnglePolicy A n (k+1), BiasRecover Δ d R (anglesToLevels E p)) ↔
        d+widths W n k (firstWidth Δ W n)/2≤R) :=
  ⟨(adaptive_lift_iff E onto rangeOK _).trans (adaptive_optimal hD hW hn k d R hd).1,
   (adaptive_lift_iff E onto rangeOK _).trans (adaptive_optimal hD hW hn k d R hd).2⟩

end BandADC

