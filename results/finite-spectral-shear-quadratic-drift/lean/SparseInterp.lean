import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
noncomputable section
namespace Sparse
theorem interp3 (S : Finset (Fin 5)) (hs : S.card≤3) (f : ℕ→ℝ) :
 ∃ A B C : ℝ, ∀ j∈S, A+(j.val:ℝ)*B+(j.val:ℝ)^2*C = f j := by
 obtain ⟨U,hu,_,hc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hs
    (show 3≤(Finset.univ : Finset (Fin 5)).card by decide)
 obtain ⟨i,j,k,hij,hik,hjk,hU⟩ := Finset.card_eq_three.mp hc
 let x : ℝ := i.val
 let y : ℝ := j.val
 let z : ℝ := k.val
 have nexy : x≠y := by dsimp [x,y]; exact_mod_cast (Fin.val_ne_of_ne hij)
 have nexz : x≠z := by dsimp [x,z]; exact_mod_cast (Fin.val_ne_of_ne hik)
 have neyz : y≠z := by dsimp [y,z]; exact_mod_cast (Fin.val_ne_of_ne hjk)
 let u := f i / ((x-y)*(x-z))
 let v := f j / ((y-x)*(y-z))
 let w := f k / ((z-x)*(z-y))
 refine ⟨u*y*z+v*x*z+w*x*y, -u*(y+z)-v*(x+z)-w*(x+y),u+v+w,?_⟩
 intro n hn
 have h := hu hn; rw [hU] at h
 simp only [Finset.mem_insert,Finset.mem_singleton] at h
 rcases h with rfl|rfl|rfl
 · change _+x*_+x^2*_=_
   calc _ = u*((x-y)*(x-z)) := by ring
        _ = _ := div_mul_cancel₀ _ (mul_ne_zero (sub_ne_zero.mpr nexy) (sub_ne_zero.mpr nexz))
 · change _+y*_+y^2*_=_
   calc _ = v*((y-x)*(y-z)) := by ring
        _ = _ := div_mul_cancel₀ _ (mul_ne_zero (sub_ne_zero.mpr nexy.symm) (sub_ne_zero.mpr neyz))
 · change _+z*_+z^2*_=_
   calc _ = w*((z-x)*(z-y)) := by ring
        _ = _ := div_mul_cancel₀ _ (mul_ne_zero (sub_ne_zero.mpr nexz.symm) (sub_ne_zero.mpr neyz.symm))
#print axioms interp3
end Sparse
