import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace FW.Multi
variable {S I:Type*} [Fintype S]
abbrev Vec (S:Type*) := EuclideanSpace ℂ S
theorem proj_budget (U:I→Submodule ℂ (Vec S)) (ho:Pairwise fun i j=>Submodule.IsOrtho (U i) (U j))
 (t:Finset I) (y:Vec S) : (∑ i∈t,‖(U i).starProjection y‖^2)+‖y-∑i∈t,(U i).starProjection y‖^2=‖y‖^2 := by
  classical
  induction t using Finset.induction_on generalizing y with
  | empty => simp
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    have h:=ih (y-(U i).starProjection y)
    have hz (j:I) (hj:j∈t) : (U j).starProjection (y-(U i).starProjection y)=(U j).starProjection y := by
      have z:= (ho (show j≠i by rintro rfl; exact hi hj)).starProjection_comp_starProjection
      have zz:=DFunLike.congr_fun z y
      have zz' : (U j).starProjection ((U i).starProjection y)=0 := by simpa using zz
      rw [map_sub,zz',sub_zero]
    have hsum : (∑ j∈t,‖(U j).starProjection (y-(U i).starProjection y)‖^2)=
       ∑ j∈t,‖(U j).starProjection y‖^2 := by
      apply Finset.sum_congr rfl; intro j hj
      rw [hz j hj]
    have hp:(∑j∈t,(U j).starProjection (y-(U i).starProjection y))=∑j∈t,(U j).starProjection y := Finset.sum_congr rfl hz
    rw [hsum,hp,sub_sub] at h
    have p:=(U i).norm_sq_eq_add_norm_sq_starProjection y
    rw [Submodule.starProjection_orthogonal_val] at p
    linarith
theorem proj_sum (U:I→Submodule ℂ (Vec S)) (ho:Pairwise fun i j=>Submodule.IsOrtho (U i) (U j))
 (t:Finset I) (y:Vec S) : (∑ i∈t,‖(U i).starProjection y‖^2)≤‖y‖^2 := by
 have h:=proj_budget U ho t y
 linarith [sq_nonneg ‖y-∑i∈t,(U i).starProjection y‖]
end FW.Multi
