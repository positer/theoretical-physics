import FWNext.Multi
import FWNext.Orthogonal
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Complex
namespace FW.Multi
variable {S I A:Type*} [Fintype S] [Fintype I]
def pack (y:S→ℂ) : Vec S := WithLp.toLp 2 y
theorem packed_energy (y:S→ℂ) : ‖pack y‖^2=energy y := by
  rw [EuclideanSpace.norm_sq_eq]; simp [pack,energy,Complex.sq_norm]
def projector (U:Submodule ℂ (Vec S)) : Effect S S where
  K := {toFun:=fun y=>WithLp.ofLp (U.starProjection (pack y))
        map_add':=by intros; simp [pack,WithLp.toLp_add]
        map_smul':=by intros; simp [pack,WithLp.toLp_smul]}
  contract y := by
    rw [←packed_energy,←packed_energy]
    change ‖U.starProjection (pack y)‖^2≤‖pack y‖^2
    gcongr; exact U.norm_starProjection_apply_le _
theorem proj_out (U:Submodule ℂ (Vec S)) (y:S→ℂ) :
 outcome (projector U) y=‖U.starProjection (pack y)‖^2 := (packed_energy _).symm
def projTest (U:I→Submodule ℂ (Vec S)) (ho:Pairwise fun i j=>Submodule.IsOrtho (U i) (U j)) : Test I S S where
  e i:=projector (U i)
  total y:=by simpa only [proj_out,packed_energy] using proj_sum U ho Finset.univ (pack y)
/-- The unused outcome is a concrete linear Kraus map, not a probability assumption. -/
def missingProjector (U:I→Submodule ℂ (Vec S)) (ho:Pairwise fun i j=>Submodule.IsOrtho (U i) (U j)) : Effect S S where
  K:=LinearMap.id - ∑i,(projector (U i)).K
  contract y:=by
    have h:=proj_budget U ho Finset.univ (pack y)
    have pos:0≤∑i,‖(U i).starProjection (pack y)‖^2 := Finset.sum_nonneg (fun i _=>sq_nonneg _)
    rw [←packed_energy,←packed_energy]
    simpa [pack,LinearMap.sum_apply,projector,WithLp.toLp_sum,WithLp.toLp_sub] using
      (show ‖pack y-∑i,(U i).starProjection (pack y)‖^2≤‖pack y‖^2 by linarith)
theorem completed_Born (U:I→Submodule ℂ (Vec S)) (ho:Pairwise fun i j=>Submodule.IsOrtho (U i) (U j)) (y:S→ℂ) :
 (∑i,outcome ((projTest U ho).e i) y)+outcome (missingProjector U ho) y=energy y := by
  have h:=proj_budget U ho Finset.univ (pack y)
  change (∑i,outcome (projector (U i)) y)+energy _=energy y
  simp only [proj_out,←packed_energy]
  simpa [pack,missingProjector,LinearMap.sum_apply,projector,WithLp.toLp_sum,WithLp.toLp_sub] using h
theorem cell_test (v:I→A→S→ℂ) (h:∀i j,i≠j→∀a b,ip (v i a) (v j b)=0) :
  ∃ T:Test I S S,∀i a,outcome (T.e i) (v i a)=energy (v i a) := by
  let U:=fun i=>Submodule.span ℂ (Set.range (fun a=>pack (v i a)))
  have ho:Pairwise fun i j=>Submodule.IsOrtho (U i) (U j) := by
    intro i j ne; apply Submodule.isOrtho_span.mpr; rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact (ip_realization _ _).trans (h i j ne a b)
  refine ⟨projTest U ho,?_⟩
  intro i a
  have hmem:pack (v i a)∈U i := Submodule.subset_span (Set.mem_range_self a)
  change outcome (projector (U i)) _=_
  rw [proj_out,Submodule.starProjection_eq_self_iff.mpr hmem,packed_energy]
end FW.Multi
