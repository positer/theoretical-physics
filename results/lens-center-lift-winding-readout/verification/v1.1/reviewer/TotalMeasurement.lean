import FWNext.Sharp
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open FW FW.Multi
namespace Gate
variable {I S A : Type*} [Fintype I] [Fintype S]
def total {O:Type*} [Fintype O] (T : Test I S O) := ∀ y, ∑ i,outcome (T.e i) y = energy y
variable (U : I → Submodule ℂ (Vec S))
variable (H : Pairwise fun i j => Submodule.IsOrtho (U i) (U j))
def splitMap [DecidableEq I] (i0 i:I) : (S→ℂ) →ₗ[ℂ] (Bool × S → ℂ) where
  toFun y z := if z.1 then if i=i0 then (missingProjector U H).K y z.2 else 0
               else (projector (U i)).K y z.2
  map_add' y t := by funext z; rcases z with ⟨b,s⟩; cases b <;> by_cases h:i=i0 <;> simp [h]
  map_smul' c y := by funext z; rcases z with ⟨b,s⟩; cases b <;> by_cases h:i=i0 <;> simp [h]
theorem splitEnergy [DecidableEq I] (i0 i:I) (y:S→ℂ) :
 energy (splitMap U H i0 i y)=outcome ((projTest U H).e i) y+
      (if i=i0 then outcome (missingProjector U H) y else 0) := by
  by_cases h:i=i0 <;> simp [energy,Fintype.sum_prod_type,splitMap, h, outcome,projTest,add_comm]
def completeCells (i0:I) : Test I S (Bool × S) := by
  classical
  have E (y:S→ℂ) : (∑i,energy (splitMap U H i0 i y)) = energy y := by
    simpa [splitEnergy,Finset.sum_add_distrib] using completed_Born U H y
  refine ⟨fun i => ⟨splitMap U H i0 i, fun y => ?_⟩,fun y=>(E y).le⟩
  rw [←E y]; exact Finset.single_le_sum (f:=fun j=>energy (splitMap U H i0 j y)) (fun j _=>energy_nn _) (Finset.mem_univ i)
theorem completeCells_total (i0:I) : total (completeCells U H i0) := by
  classical
  intro y
  change (∑i,energy (splitMap U H i0 i y))=energy y
  simpa [splitEnergy,Finset.sum_add_distrib] using completed_Born U H y
theorem fullCells (i0:I) (v:I→A→S→ℂ) (h:∀i j,i≠j→∀a b,ip (v i a) (v j b)=0) :
 ∃T:Test I S (Bool × S), total T ∧ ∀i a,outcome (T.e i) (v i a)=energy (v i a) := by
  classical
  let V:=fun i=>Submodule.span ℂ (Set.range (fun a=>pack (v i a)))
  have ho:Pairwise fun i j=>Submodule.IsOrtho (V i) (V j) := by
    intro i j ne; apply Submodule.isOrtho_span.mpr; rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact (ip_realization _ _).trans (h i j ne a b)
  refine ⟨completeCells V ho i0,completeCells_total V ho i0,fun i a=>?_⟩
  have hmem:pack (v i a)∈V i := Submodule.subset_span (Set.mem_range_self a)
  have orig:outcome ((projTest V ho).e i) (v i a)=energy (v i a) := by
    change outcome (projector (V i)) _=_
    rw [proj_out,Submodule.starProjection_eq_self_iff.mpr hmem,packed_energy]
  apply le_antisymm (((completeCells V ho i0).e i).contract (v i a))
  change _ ≤ energy (splitMap V ho i0 i (v i a))
  rw [splitEnergy,orig]; apply le_add_of_nonneg_right; split
  · exact energy_nn _
  · exact le_rfl
theorem five_normalized (c:Bool) :
 ∃T:Test (Fin 5) (Fin 5) (Bool × Fin 5), total T ∧
 ∀i,mprob (T.e i) (flat 5) (fun a=>3*a.val) (lifts c i)=1 := by
 let v:=fun i b=>branch (flat 5) (fun a=>3*a.val) (lifts c i) b
 have hz (n:Fin 15) (hn:fiveZero n):moment (flat 5) (fun a=>3*a.val) n.val=0 := by
   apply flat_zero
   · exact (show ∀k:Fin 15,fiveZero k→¬15∣k.val*3 by decide) n hn
   · exact ⟨n.val,by omega⟩
 have orth:∀i j,i≠j→∀a b,ip (v i a) (v j b)=0 := by
   intro i j ne a b
   obtain ⟨d,hd,e⟩:=diff_only c i j ne a b
   exact (branch_inner _ _ _ _ a b d e).trans (hz d hd)
 obtain ⟨T,hT,h⟩:=fullCells 0 v orth
 refine ⟨T,hT,fun i=>?_⟩
 rw [prob_branches,h i false,h i true]
 norm_num [v,branch_norm,flat_norm (by decide : 0<5)]
theorem ten_normalized : ∃T:Test Ten (Fin 15) (Bool × Fin 15),total T ∧ tenScore T (flat 15) Fin.val=4/5 := by
  let v:=fun i b=>branch (flat 15) Fin.val (w10 i) (takeDoublet i b)
  have H:∀i j,i≠j→∀a b,ip (v i a) (v j b)=0 := by
    intro i j hij a b
    obtain ⟨d,hd,eq⟩:=code_sep i j hij a b
    rw [show ip (v i a) (v j b)=moment (flat 15) Fin.val d.val from branch_inner (flat 15) Fin.val _ _ _ _ d eq]
    simpa using flat_zero 15 1 d.val (by exact (show ∀k:Fin 15,k≠0→¬15∣k.val*1 by decide) d hd) (by simp)
  obtain ⟨T,complete,hT⟩:=fullCells (0,false) v H
  have tr (i:Ten):trScore T (flat 15) Fin.val i=1 := by
    simpa [trScore,v,takeDoublet,branch_norm,flat_norm (by decide : 0<15)] using hT i false
  have good (g:Fin 5):duScore T (flat 15) Fin.val (g,false)=1 := by
    simpa [duScore,v,takeDoublet,branch_norm,flat_norm (by decide : 0<15)] using hT (g,false) true
  have bad (g:Fin 5):duScore T (flat 15) Fin.val (g,true)=0 := by
    let y:=branch (flat 15) Fin.val (w10 (g,true)) true
    have h0:outcome (T.e (g,false)) y=1 := by simpa [y,duScore,branch,doublet_pair] using good g
    exact cross_zero T (by simp) y (by simp [y,branch_norm,flat_norm (by decide : 0<15)]) h0
  refine ⟨T,complete,?_⟩
  rw [scoreSplit]
  simp [tr,Fintype.sum_prod_type,good,bad]
  norm_num
end Gate
