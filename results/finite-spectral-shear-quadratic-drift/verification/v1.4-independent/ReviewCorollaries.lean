import SparseThreshold
noncomputable section
namespace ColdReview
open CalShear RawSection Sparse SwitchLC

/-- Intermediate experimental convention: only the central DC cell is fixed exactly,
not the whole zero angular band; full post-DFT noise bounds remain. -/
def SingleDC (Y : Full) (v : ℝ) : Prop :=
  ∀ (j : Fin 5) (c : Control), Y j (0,0) zband c = (40*v:ℝ)
def SingleAch (L : Locks) (u : ℕ→ℤ) (g T v η : ℝ) (p : ℤ) (r : ℝ) :=
  ∃ F : Full→ℝ, ∀ Y y, World L u g T v η p false Y y → SingleDC Y v → Near (F Y) y r

theorem single_sandwich (L : Locks) (u : ℕ→ℤ) (g T v η : ℝ) (p : ℤ) (r : ℝ) :
 (Ach L u g T v η p false r → SingleAch L u g T v η p r) ∧
 (SingleAch L u g T v η p r → Ach L u g T v η p true r) := by
 constructor
 · rintro ⟨F,hF⟩; exact ⟨F,fun Y y hw _ => hF Y y hw⟩
 · rintro ⟨F,hF⟩; refine ⟨F,?_⟩
   rintro Y y ⟨h,c,hc,D,gain,hy,vis,lock,dc,noise⟩
   apply hF
   · exact ⟨h,c,hc,D,gain,hy,vis,lock,fun h=>False.elim (Bool.noConfusion h),noise⟩
   · intro j c; simpa using dc rfl j (0,0) c

theorem three_single (S : Finset (Fin 5)) (L : Locks) (hs : S.card≤3)
 (hm : ∀ x w j,L x w j → j∈S) (u : ℕ→ℤ) (g T v η : ℝ) (p : ℤ) (r : ℝ)
 (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v) :
 SingleAch L u g T v η p r ↔ CanS u (2*Real.arcsin (η/v)) r :=
 ⟨fun h=>(three_exact S L hs hm u g T v η p true r hg hT hp he hlt).1 ((single_sandwich ..).2 h),
  fun h=>(single_sandwich ..).1 ((three_exact S L hs hm u g T v η p false r hg hT hp he hlt).2 h)⟩

theorem four_single (L : Locks) (n : Bool) (on : ∀ j∈mask n,L true true j)
 (g T v η : ℝ) (p : ℤ) (r : ℝ) (hg : 0<g) (hT : 0<T) (hp : 0<p)
 (he : 0≤η) (hlt : η<v) (small : Real.arcsin (η/v)<Real.pi/60) :
 SingleAch L (code n) g T v η p r ↔ amp n (Real.arcsin (η/v))≤r :=
 ⟨fun h=>(four_exact L n on g T v η p true r hg hT hp he hlt small).1 ((single_sandwich ..).2 h),
  fun h=>(single_sandwich ..).1 ((four_exact L n on g T v η p false r hg hT hp he hlt small).2 h)⟩

theorem zero_least (n : Bool) (g T v : ℝ) (p : ℤ) (dc : Bool)
 (hg : 0<g) (hT : 0<T) (hp : 0<p) (hv : 0<v) :
 IsLeast {k : ℕ | ∃ (S : Finset (Fin 5)) (L : Locks), S.card=k ∧
   (∀ x w j,L x w j → j∈S) ∧ Ach L (code n) g T v 0 p dc 0} 0 := by
 constructor
 · refine ⟨∅,fun _ _ _=>False, by simp, fun _ _ _ h => h.elim, ?_⟩
   have low : Real.arcsin (0/v)<Real.pi/60 := by simp; positivity
   apply (three_risk ∅ _ (by simp) (fun _ _ _ h=>False.elim h) n g T v 0 p dc 0 hg hT hp le_rfl hv low).2
   cases n <;> simp [amp]
 · intro _ _; exact Nat.zero_le _
#print axioms single_sandwich
#print axioms three_single
#print axioms four_single
#print axioms zero_least
end ColdReview
