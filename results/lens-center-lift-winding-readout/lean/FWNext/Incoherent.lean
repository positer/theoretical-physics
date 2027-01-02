import FWNext.Fourier
import FWNext.Mixed
set_option autoImplicit false
noncomputable section
open Complex
namespace FW.Multi
def basisKet (a s:Fin 5):ℂ := if s=a then 1 else 0
theorem basis_energy (a:Fin 5):energy (basisKet a)=1 := by simp [energy,basisKet,apply_ite normSq]
def incoherent : Ensemble (Fin 5) (Fin 5) where
 wt _:=1/5
 nn _:=by norm_num
 mass:=by norm_num
 x:=basisKet
 unit:=basis_energy
theorem same_diagonal (s:Fin 5) : avg incoherent (fun a=>normSq (basisKet a s))=normSq (flat 5 s) := by
  simp [avg,incoherent,basisKet,apply_ite normSq,flat_weight,Finset.sum_ite_eq]
theorem basis_read {O:Type*} [Fintype O] (E:Effect (Fin 5) O) (a:Fin 5) (f:Fin 5→ℕ) (w:ℕ) :
  mprob E (basisKet a) f w=outcome E (basisKet a) := by
  have hh (b:Bool):branch (basisKet a) f w b=ζ^(xi w b*f a) • basisKet a := by
    funext s; by_cases h:s=a <;> simp [branch,phaseState,basisKet,h]
  have hc (b:Bool):outcome E (branch (basisKet a) f w b)=outcome E (basisKet a) := by
    rw [hh,outcome,map_smul,energy_arm _ _ (by simp [norm_pow,root_unit])];rfl
  rw [prob_branches,hc,hc];ring
theorem incoherent_impossible {O:Type*} [Fintype O] (T:Test (Fin 5) (Fin 5) O) (f:Fin 5→ℕ) :
 ¬∀i,avg incoherent (fun a=>mprob (T.e i) (basisKet a) f (w5 i))=1 := by
  intro hh
  have yes (i:Fin 5):outcome (T.e i) (basisKet 0)=1 := by
    have h:=hh i; simp only [basis_read] at h
    exact mean_sat incoherent _ (fun a=>(read_bounds _ _ (basis_energy a)).2) h 0 (by norm_num [incoherent])
  have z:=cross_zero T (by decide : (0:Fin 5)≠1) (basisKet 0) (basis_energy 0) (yes 1)
  linarith [yes 0]
end FW.Multi
