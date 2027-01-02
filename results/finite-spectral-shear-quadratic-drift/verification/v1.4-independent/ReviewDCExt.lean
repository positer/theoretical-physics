import ReviewStrongAll
import ReviewCorollaries
noncomputable section
namespace ColdReview
open CalShear RawSection Sparse SwitchLC ColdStrong
theorem full_single (n : Bool) (S : Finset (Fin 5)) (L : Locks) (g T v η : ℝ) (p : ℤ) (r : ℝ)
 (on : ∀j∈S,L true true j) (off : ∀x w j,L x w j→j∈S)
 (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v)
 (small : Real.arcsin (η/v)<Real.pi/400) :
 SingleAch L (code n) g T v η p r ↔ maskRisk n S (Real.arcsin (η/v))≤r :=
 ⟨fun h=>(full_mask_table n S L g T v η p true r on off hg hT hp he hlt small).1 ((single_sandwich ..).2 h),
  fun h=>(single_sandwich ..).1 ((full_mask_table n S L g T v η p false r on off hg hT hp he hlt small).2 h)⟩
def StrongSingle (S : Mask) (u : ℕ→ℤ) (g T v η : ℝ) (p : ℤ) (r : ℝ) :=
 ∃ F : Full→ℝ, ∀ Y y, StrongWorld S u g T v η p false Y y → SingleDC Y v → Near (F Y) y r
theorem strong_single_sandwich (S : Mask) (u : ℕ→ℤ) (g T v η : ℝ) (p : ℤ) (r : ℝ) :
 (StrongAch S u g T v η p false r → StrongSingle S u g T v η p r) ∧
 (StrongSingle S u g T v η p r → StrongAch S u g T v η p true r) := by
 constructor
 · rintro ⟨F,hF⟩; exact ⟨F,fun Y y hw _ => hF Y y hw⟩
 · rintro ⟨F,hF⟩; refine ⟨F,?_⟩
   rintro Y y ⟨h,c,hc,D,gain,hy,vis,lock,dc,noise⟩
   apply hF
   · exact ⟨h,c,hc,D,gain,hy,vis,lock,fun h=>False.elim (Bool.noConfusion h),noise⟩
   · intro j c; simpa using dc rfl j (0,0) c
theorem strong_full_single (n : Bool) (S : Mask) (g T v η : ℝ) (p : ℤ) (r : ℝ)
 (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v)
 (small : Real.arcsin (η/v)<Real.pi/400) :
 StrongSingle S (code n) g T v η p r ↔ maskRisk n S (Real.arcsin (η/v))≤r :=
 ⟨fun h=>(all_strong n S g T v η p true r hg hT hp he hlt small).1 ((strong_single_sandwich ..).2 h),
  fun h=>(strong_single_sandwich ..).1 ((all_strong n S g T v η p false r hg hT hp he hlt small).2 h)⟩
#print axioms full_single
#print axioms strong_single_sandwich
#print axioms strong_full_single
end ColdReview
