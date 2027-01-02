import FWNext.Mixed
import FWNext.Fibers
import FWNext.Incoherent
import FWNext.Witness
import FWNext.Density
import FW.Restricted
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Complex
namespace FW.Multi
variable {S O I:Type*} [Fintype S] [Fintype O] [Fintype I]
theorem physical_prob (T:Test I S O) (i:I) (x:S→ℂ) (f:S→ℕ) (w:ℕ) :
 (∑a:Fin 5,∑b:Fin 5,outcome (T.e i) (joint x f w a b))=
 (3*outcome (T.e i) (branch x f w false)+2*outcome (T.e i) (branch x f w true))/5 :=
 (singlet_Born (T.e i) x f w).trans (prob_branches (T.e i) x f w)
theorem five_iff_cross (x:S→ℂ) (f:S→ℕ) (hx:energy x=1) :
 (∃ T:Test (Fin 5) S S,∀i,mprob (T.e i) x f (w5 i)=1) ↔
 ∀i j:Fin 5,i≠j→∀a b,ip (branch x f (w5 i) a) (branch x f (w5 j) b)=0 := by
  rw [five_iff x f hx]
  constructor
  · intro h i j ne a b
    obtain ⟨d,hd,e⟩:=proper_difference i j a b ne
    exact (branch_inner x f _ _ a b d e).trans (h d hd)
  · intro h d hd
    obtain ⟨i,j,a,b,ne,e⟩:=five_differences d hd
    exact (branch_inner x f _ _ a b d e).symm.trans (h i j ne a b)
def fiveFeasible (m:ℕ):Prop := ∃(n o:ℕ)(T:Test (Fin 5) (Fin n) (Fin o))(x:Fin n→ℂ)(f:Fin n→ℕ),
 energy x=1 ∧ (∀s,f s≤m) ∧ ∀i,mprob (T.e i) x f (w5 i)=1
def tenFeasible (m:ℕ):Prop := ∃(n o:ℕ)(T:Test Ten (Fin n) (Fin o))(x:Fin n→ℂ)(f:Fin n→ℕ),
 energy x=1 ∧ (∀s,f s≤m) ∧ tenScore T x f=4/5
theorem five_exact : IsLeast {m|fiveFeasible m} 12 := by
  constructor
  · obtain ⟨T,h⟩:=five_witness
    exact ⟨5,5,T,flat 5,fun s=>3*s.val,flat_norm (by decide),by decide,h⟩
  · rintro m ⟨n,o,T,x,f,hx,hb,h⟩; exact five_min_lower T x f hx hb h
theorem ten_exact : IsLeast {m|tenFeasible m} 14 := by
  constructor
  · obtain ⟨T,h⟩:=fullWitness
    exact ⟨15,15,T,flat 15,Fin.val,flat_norm (by decide),by decide,h⟩
  · rintro m ⟨n,o,T,x,f,hx,hb,h⟩; exact ten_min_lower T x f hx hb h
end FW.Multi
