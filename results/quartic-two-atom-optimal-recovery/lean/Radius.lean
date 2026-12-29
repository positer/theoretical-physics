import Std

/- A representation-independent proof, parameterized only by the order laws and
Dedekind completeness of the scalar line. No assumption about optimal recovery,
moment identification, extremizers, or the finite-atom prior is made. -/
namespace SACQ
universe u v w
def HasLubs (K : Type u) [LE K] : Prop :=
  ∀ P : K → Prop, (∃ x, P x) → (∃ b, ∀ x, P x → x ≤ b) →
    ∃ b, (∀ x, P x → x ≤ b) ∧ (∀ z, (∀ x, P x → x ≤ z) → b ≤ z)

theorem fiberCriterion {K : Type u} [LE K] (z : K)
    (tr : ∀ {x y z : K}, x ≤ y → y ≤ z → x ≤ z)
    (lub : HasLubs K) {S : Type v} {D : Type w} (obs : S → D → Prop)
    (lo hi : S → K) :
    (∃ F : D → K, ∀ s d, obs s d → lo s ≤ F d ∧ F d ≤ hi s) ↔
    (∀ s t d, obs s d → obs t d → lo s ≤ hi t) := by
  constructor
  · rintro ⟨F,h⟩ s t d hs ht
    exact tr (h s d hs).1 (h t d ht).2
  · intro hp
    have hchoice : ∀ d, ∃ v, ∀ s, obs s d → lo s ≤ v ∧ v ≤ hi s := by
      intro d
      by_cases hn : ∃ s, obs s d
      · obtain ⟨s,hs⟩ := hn
        let P : K → Prop := fun x => ∃ s, obs s d ∧ lo s = x
        have ne : ∃ x, P x := ⟨lo s, s, hs, rfl⟩
        have upper (t) (ht : obs t d) : ∀ x, P x → x ≤ hi t := by
          rintro x ⟨i,hi,rfl⟩
          exact hp i t d hi ht
        obtain ⟨v,hv,least⟩ := lub P ne ⟨hi s,upper s hs⟩
        exact ⟨v,fun t ht => ⟨hv (lo t) ⟨t,ht,rfl⟩,least (hi t) (upper t ht)⟩⟩
      · exact ⟨z,fun s hs => False.elim (hn ⟨s,hs⟩)⟩
    exact ⟨fun d => Classical.choose (hchoice d),fun s d => Classical.choose_spec (hchoice d) s⟩

theorem intervalsOverlap {K : Type u} [LE K]
    (refl : ∀ a : K, a ≤ a) (tr : ∀ {x y z : K}, x ≤ y → y ≤ z → x ≤ z)
    (total : ∀ a b : K, a ≤ b ∨ b ≤ a)
    {l u m v : K} (h₁ : l ≤ u) (h₂ : m ≤ v) :
    (∃ y, (l ≤ y ∧ y ≤ u) ∧ (m ≤ y ∧ y ≤ v)) ↔ l ≤ v ∧ m ≤ u := by
  constructor
  · rintro ⟨y,⟨hly,hyu⟩,hmy,hyv⟩
    exact ⟨tr hly hyv,tr hmy hyu⟩
  · intro h
    cases total l m with
    | inl hm => exact ⟨m,⟨hm,h.2⟩,refl _,h₂⟩
    | inr hl => exact ⟨l,⟨refl _,h₁⟩,hl,h.1⟩

section Raw
variable {K : Type u} [LE K] [OfNat K 0] [OfNat K 1] [Neg K] [Add K]
def fsum {n : Nat} (f : Fin n → K) : K := Fin.foldl n (fun v i => v + f i) 0

/-- Closed node interval; nonnegative weights, repetition and zero entries allowed. -/
structure Prior (K : Type u) [LE K] [OfNat K 0] [OfNat K 1] [Neg K] [Add K] (h : Nat) where
  x : Fin h → K
  w : Fin h → K
  loc : ∀ i, -(1 : K) ≤ x i ∧ x i ≤ 1
  pos : ∀ i, 0 ≤ w i
  mass : fsum w = 1

variable [Mul K] [HPow K Nat K] [Sub K] [Div K]
def integral {h} (s : Prior K h) (f : K → K) : K := fsum (fun i => s.w i * f (s.x i))
def low {h} (s : Prior K h) (j : Fin (2*h-1)) : K := integral s (fun x => x ^ j.val)
def probe {h} (q : Fin ((2*h-1)+1) → K) (s : Prior K h) : K :=
  integral s (fun x => fsum (fun i => q i * x ^ i.val))
def holdout {h} (a : K) (s : Prior K h) : K := integral s (fun x => 1 / (a-x))
abbrev Datum (K : Type u) (h : Nat) := (Fin (2*h-1) → K) × K

/-- Observations are exact moments and a single bounded-error scalar. -/
def consistent {h} (q : Fin ((2*h-1)+1) → K) (σ : K) (s : Prior K h) (d : Datum K h) :=
  low s = d.1 ∧ probe q s - σ ≤ d.2 ∧ d.2 ≤ probe q s + σ

/-- At each proposed radius r this is both necessary and sufficient, over all
estimators, all admissible priors, and all error realizations. The only
order/field hypotheses below concern the scalar line (for real σ≥0 they hold),
not any asserted property of the model. r need not be assumed positive.
No existence of a maximizer, continuity or compactness is assumed. -/
theorem rawRadiusIff {h : Nat} (a σ r : K) (q : Fin ((2*h-1)+1) → K)
    (refl : ∀ x : K, x ≤ x) (tr : ∀ {x y z : K}, x ≤ y → y ≤ z → x ≤ z)
    (total : ∀ x y : K, x ≤ y ∨ y ≤ x)
    (nonnegwidth : ∀ x : K, x - σ ≤ x + σ) (lub : HasLubs K) :
    (∃ F : Datum K h → K, ∀ (s : Prior K h) d, consistent q σ s d →
       holdout a s - r ≤ F d ∧ F d ≤ holdout a s + r) ↔
    (∀ (s t : Prior K h), low s = low t →
       probe q s - σ ≤ probe q t + σ → probe q t - σ ≤ probe q s + σ →
       holdout a s - r ≤ holdout a t + r) := by
  rw [fiberCriterion 0 tr lub (consistent q σ) (fun s => holdout a s - r) (fun s => holdout a s + r)]
  constructor
  · intro H s t heq c1 c2
    obtain ⟨y,hy,hy'⟩ := (intervalsOverlap refl tr total (nonnegwidth (probe q s))
      (nonnegwidth (probe q t))).mpr ⟨c1,c2⟩
    exact H s t (low t, y) ⟨heq,hy⟩ ⟨rfl,hy'⟩
  · intro H s t d hs ht
    exact H s t (hs.1.trans ht.1.symm) (tr hs.2.1 ht.2.2) (tr ht.2.1 hs.2.2)
end Raw
#print axioms fiberCriterion
#print axioms intervalsOverlap
#print axioms rawRadiusIff
end SACQ
