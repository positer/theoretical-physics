import FW.Endpoints
set_option autoImplicit false
noncomputable section
open Complex
namespace FW
variable {S O : Type*} [Fintype S] [Fintype O]
def mask (f:S→Bool) (v:Bool) : (S→ℂ)→ₗ[ℂ](S→ℂ) where
  toFun x:=fun j=>if f j=v then x j else 0
  map_add' := by intro x y;funext j;split <;> simp_all
  map_smul' := by intro s x;funext j;split <;> simp_all
theorem mask_energy (f:S→Bool) (x:S→ℂ) : energy ((mask f false) x)+energy ((mask f true) x)=energy x := by
  unfold energy; rw [←Finset.sum_add_distrib]; apply Finset.sum_congr rfl;intro j _
  cases h:f j <;> simp [mask,h]
def foldEffect (f:S→Bool) (E:Effect S O) : Detector S O where
  A := E.K.comp (mask f false)
  B := E.K.comp (mask f true)
  contract a b := by
    simp only [LinearMap.comp_apply,←map_add]
    apply le_trans (E.contract _)
    unfold energy; rw [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum;intro j _;cases h:f j <;> simp [mask,h,normSq_nonneg]
def routed {R:Type*} (f:Fin 5×R→ℕ) (x:Fin 5×R→ℂ) (w:ℕ) :=
  fun j=>W w (f j) j.1*x j
theorem fold_prob {R:Type*} [Fintype R] (E:Effect (Fin 5×R) O) (f:Fin 5×R→ℕ)
    (hf:∀j,f j≤1) (x:Fin 5×R→ℂ) (w:ℕ) :
    outcome E (routed f x w)=prob (foldEffect (fun j=>decide (f j=1)) E)
      (mask (fun j=>decide (f j=1)) false x)
      (loop w 1 (mask (fun j=>decide (f j=1)) true x)) := by
  simp only [outcome,prob,foldEffect,LinearMap.comp_apply,←map_add]
  congr 2; funext j; have hh:=hf j
  rcases (by omega : f j=0 ∨ f j=1) with h|h <;> simp [h,mask,loop,routed,W]
theorem no_colored_one {R:Type*} [Fintype R] (E:Effect (Fin 5×R) O)
    (f:Fin 5×R→ℕ) (hf:∀j,f j≤1) (x:Fin 5×R→ℂ) (hx:energy x=1) :
    outcome E (routed f x 5)-outcome E (routed f x 8)<1 := by
  rw [fold_prob E f hf,fold_prob E f hf]
  apply lt_of_le_of_lt (physical_upper _ _ _ _ (by rwa [mask_energy]))
  simpa using k1_nonperfect
end FW
