import SparseLower
import SparseFour
noncomputable section
namespace Sparse
open CalShear PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC RawSection

/-- Only the single positive sideband used by the decoder is phase-locked at these frames. -/
def one (S : Finset (Fin 5)) : Locks := fun x w j => x=true ∧ w=true ∧ j∈S

theorem three_risk (S : Finset (Fin 5)) (L : Locks) (hs : S.card≤3)
 (hm : ∀ x w j,L x w j → j∈S) (n : Bool) (g T v η : ℝ) (p : ℤ) (dc : Bool) (r : ℝ)
 (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v)
 (small : Real.arcsin (η/v)<Real.pi/60) :
 Ach L (code n) g T v η p dc r ↔ amp n (2*Real.arcsin (η/v))≤r := by
 let α:= Real.arcsin (η/v)
 have ha : 0≤α := Real.arcsin_nonneg.mpr (div_nonneg he (he.trans hlt.le))
 have hsafe : (if n then 30 else 18)*(2*α)<Real.pi := by
   change α<Real.pi/60 at small; cases n <;> norm_num <;> linarith
 rw [three_exact S L hs hm _ _ _ _ _ _ _ _ hg hT hp he hlt,same_codes]
 exact exact_small n (2*α) r (by positivity) hsafe

/-- The optimum counts distinct *prelocked frames*, not measurements, gates or ancillary resources. -/
theorem minimum_frames (n : Bool) (g T v η : ℝ) (p : ℤ) (dc : Bool)
 (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v)
 (apos : 0<Real.arcsin (η/v)) (small : Real.arcsin (η/v)<Real.pi/60) :
 IsLeast {k : ℕ | ∃ (S : Finset (Fin 5)) (L : Locks), S.card=k ∧
   (∀ x w j,L x w j → j∈S) ∧ Ach L (code n) g T v η p dc (amp n (Real.arcsin (η/v)))} 4 := by
 constructor
 · refine ⟨mask n,one (mask n),?_,fun _ _ _ h=>h.2.2,?_⟩
   · cases n <;> decide
   · apply (four_exact _ n (fun j h=>⟨rfl,rfl,h⟩) _ _ _ _ _ _ _ hg hT hp he hlt small).2
     exact le_rfl
 · intro k hk
   obtain ⟨S,L,hs,hm,h⟩:=hk
   by_contra H
   have H3 : S.card≤3 := by omega
   have f:=(three_risk S L H3 hm n _ _ _ _ _ _ _ hg hT hp he hlt small).1 h
   cases n <;> simp [amp] at f <;> linarith

#print axioms three_risk
#print axioms minimum_frames
end Sparse
