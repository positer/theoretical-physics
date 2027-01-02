import FWNext.Projectors
import FWNext.Fourier
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Complex
namespace FW.Multi
theorem five_witness : ∃T:Test (Fin 5) (Fin 5) (Fin 5),∀i,mprob (T.e i) (flat 5) (fun a=>3*a.val) (w5 i)=1 := by
  apply (five_iff _ _ (flat_norm (by decide))).mpr; intro j hj
  apply flat_zero
  · revert j; decide
  · exact ⟨j.val,by omega⟩
def takeDoublet (i:Ten) (b:Bool):Bool := !i.2 && b
def code (i:Ten) (b:Bool) := xi (w10 i) (takeDoublet i b)
theorem code_sep (i j:Ten) (h:i≠j) (a b:Bool) : ∃ d:Fin 15,d≠0 ∧ (d.val+ code i a)%15=code j b := by revert i j a b; decide
theorem fullWitness : ∃T:Test Ten (Fin 15) (Fin 15),tenScore T (flat 15) Fin.val=4/5 := by
  let v:=fun i b=>branch (flat 15) Fin.val (w10 i) (takeDoublet i b)
  have H:∀i j,i≠j→∀a b,ip (v i a) (v j b)=0 := by
    intro i j hij a b
    obtain ⟨d,hd,eq⟩:=code_sep i j hij a b
    rw [show ip (v i a) (v j b)=moment (flat 15) Fin.val d.val from branch_inner (flat 15) Fin.val _ _ _ _ d eq]
    simpa using flat_zero 15 1 d.val (by exact (show ∀k:Fin 15,k≠0→¬15∣k.val*1 by decide) d hd) (by simp)
  obtain ⟨T,hT⟩:=cell_test v H
  have tr (i:Ten):trScore T (flat 15) Fin.val i=1 := by
    simpa [trScore,v,takeDoublet,branch_norm,flat_norm (by decide : 0<15)] using hT i false
  have good (g:Fin 5):duScore T (flat 15) Fin.val (g,false)=1 := by
    simpa [duScore,v,takeDoublet,branch_norm,flat_norm (by decide : 0<15)] using hT (g,false) true
  have bad (g:Fin 5):duScore T (flat 15) Fin.val (g,true)=0 := by
    let y:=branch (flat 15) Fin.val (w10 (g,true)) true
    have h0:outcome (T.e (g,false)) y=1 := by simpa [y,duScore,branch,doublet_pair] using good g
    exact cross_zero T (by simp) y (by simp [y,branch_norm,flat_norm (by decide : 0<15)]) h0
  refine ⟨T,?_⟩
  rw [scoreSplit]
  simp [tr,Fintype.sum_prod_type,good,bad]
  norm_num
end FW.Multi
