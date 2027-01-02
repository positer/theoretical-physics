import FiniteADC

namespace BandADC

/-- The read index can be a genuine angle, momentum, or any physical setting. This driver
does not assume that angles with equal energies can be experimentally distinguished. -/
inductive AnglePolicy (A : Type*) (n : ℕ) : ℕ → Type _
  | done : AnglePolicy A n 0
  | step {k : ℕ} (offset : ℝ) (angles : Fin n→A)
      (next : (Fin n→ℤ)→AnglePolicy A n k) : AnglePolicy A n (k+1)

def anglesToLevels {A : Type*} {n k : ℕ} (E : A→ℝ) : AnglePolicy A n k→Policy n k
  | .done => .done
  | .step c a t => .step c (fun i => E (a i)) (fun j => anglesToLevels E (t j))

def fixedAngles {A : Type*} {n : ℕ} :
    (k : ℕ)→(Fin k→ℝ)→(Fin k→Fin n→A)→AnglePolicy A n k
  | 0,_,_ => .done
  | k+1,c,a => .step (c 0) (a 0) (fun _ => fixedAngles k (fun j=>c j.succ) (fun j=>a j.succ))

theorem fixedAngles_project {A : Type*} {k n : ℕ} (E : A→ℝ)
    (c : Fin k→ℝ) (a : Fin k→Fin n→A) :
    anglesToLevels E (fixedAngles k c a)=static k c (fun j i => E (a j i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Policy.step _ _ _ = Policy.step _ _ _
    congr 1
    funext b
    exact ih _ _

theorem projected_admissible {A : Type*} {k n : ℕ} {E : A→ℝ} {W : ℝ}
    (hE : ∀x,E x∈Set.Icc 0 W) (p : AnglePolicy A n k) : Admissible W (anglesToLevels E p) := by
  induction p with
  | done => trivial
  | step c a t ih => exact ⟨fun i => hE _,ih⟩

theorem policy_lift {A : Type*} {k n : ℕ} (E : A→ℝ) {W : ℝ}
    (onto : Set.Icc 0 W ⊆ Set.range E) (p : Policy n k) (ha : Admissible W p) :
    ∃ q : AnglePolicy A n k, anglesToLevels E q=p := by
  induction p with
  | done => exact ⟨.done,rfl⟩
  | step c l t ih =>
    obtain ⟨a,ea⟩ := lift_levels E onto l ha.1
    choose next he using fun z => ih z (ha.2 z)
    exact ⟨.step c a next,by change Policy.step _ _ _ = Policy.step _ _ _; rw [funext ea,funext he]⟩

theorem fixed_lift_iff {A : Type*} {k n : ℕ} (E : A→ℝ) {W : ℝ}
    (onto : Set.Icc 0 W ⊆ Set.range E) (rangeOK : ∀x,E x∈Set.Icc 0 W) (P : Policy n k→Prop) :
    (∃ (c : Fin k→ℝ) (a : Fin k→Fin n→A), P (anglesToLevels E (fixedAngles k c a))) ↔
    ∃p, IsFixed p ∧ Admissible W p ∧ P p := by
  constructor
  · rintro ⟨c,a,h⟩
    exact ⟨_,⟨_,_,fixedAngles_project E c a⟩,projected_admissible rangeOK _,h⟩
  · rintro ⟨_,⟨c,l,rfl⟩,ha,hp⟩
    choose a he using fun j => lift_levels E onto (l j) ((static_adm _ _).mp ha j)
    refine ⟨c,a,?_⟩
    rw [fixedAngles_project]
    have he' : (fun j i => E (a j i))=l := by funext j i; exact he j i
    rwa [he']

theorem adaptive_lift_iff {A : Type*} {k n : ℕ} (E : A→ℝ) {W : ℝ}
    (onto : Set.Icc 0 W ⊆ Set.range E) (rangeOK : ∀x,E x∈Set.Icc 0 W) (P : Policy n k→Prop) :
    (∃q : AnglePolicy A n k, P (anglesToLevels E q)) ↔ ∃p, Admissible W p ∧ P p := by
  constructor
  · rintro ⟨q,h⟩; exact ⟨_,projected_admissible rangeOK q,h⟩
  · rintro ⟨p,ha,hp⟩; obtain ⟨q,he⟩ := policy_lift E onto p ha
    exact ⟨q,he ▸ hp⟩

end BandADC

