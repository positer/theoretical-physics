import FWNext.Moments
import FWNext.Cells
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Complex
namespace FW.Multi
variable {S I A:Type*} [Fintype S] [Fintype I]
theorem five_iff (x:S→ℂ) (f:S→ℕ) (hx:energy x=1) :
 (∃ T:Test (Fin 5) S S,∀i,mprob (T.e i) x f (w5 i)=1) ↔
 ∀j:Fin 15,fiveZero j→moment x f j.val=0 := by
  constructor
  · rintro ⟨T,h⟩; exact five_roots T x f hx h
  · intro hh
    let v:=fun i b=>branch x f (w5 i) b
    have H:∀i j,i≠j→∀a b,ip (v i a) (v j b)=0 := by
      intro i j ne a b
      obtain ⟨n,hn,hn'⟩:=proper_difference i j a b ne
      exact (branch_inner x f _ _ a b n hn').trans (hh n hn)
    obtain ⟨T,hT⟩:=cell_test v H
    refine ⟨T,fun i=>?_⟩
    rw [prob_branches]
    have hf:=hT i false; have ht:=hT i true
    simp only [v,branch_norm,hx] at hf ht
    rw [hf,ht]; norm_num
end FW.Multi
