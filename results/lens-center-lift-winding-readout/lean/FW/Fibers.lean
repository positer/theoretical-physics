import FW.Holonomy
set_option autoImplicit false
noncomputable section
open Complex
namespace FW
def invEig (w:ℕ) (i:Fin 5):ℂ := ζ^((if i.val<3 then 13 else 3)*w)
theorem invEig_spec (w:ℕ) (i:Fin 5) : eig w i*invEig w i=1 := by
  unfold eig invEig
  split <;> rw [←pow_add,primitive.pow_eq_one_iff_dvd] <;> exact ⟨w,by omega⟩
theorem invEig_star (w:ℕ) (i:Fin 5) : star (eig w i)=invEig w i := by
  have h : eig w i≠0 := by intro hz; have hn:=eigen_unit w i; rw [hz,norm_zero] at hn; norm_num at hn
  apply mul_left_cancel₀ h; rw [invEig_spec,conj_eq_inv _ (eigen_unit _ _)]
def weight (i j:Fin 5) := (if i.val<3 then 2 else 12)+(if j.val<3 then 13 else 3)
theorem entry_char (w:ℕ) (X:Matrix (Fin 5) (Fin 5) ℂ) (i j:Fin 5) :
   action w X i j=ζ^(weight i j*w)*X i j := by
  rw [action_entry,invEig_star,weight,add_mul,pow_add]; unfold eig invEig; ring
theorem fibers (w v:Fin 15) : action w.val=action v.val ↔ w.val%3=v.val%3 := by
  constructor
  · intro h
    have he := congrArg (fun f:Matrix (Fin 5) (Fin 5) ℂ → Matrix (Fin 5) (Fin 5) ℂ =>
       f (Matrix.of (fun _ _=> (1:ℂ))) (0:Fin 5) (3:Fin 5)) h
    simp only [entry_char, Matrix.of_apply,mul_one] at he
    have hc := (root_mod _ _).mp he
    have aux : ∀ a b : Fin 15,(5*a.val)%15=(5*b.val)%15 → a.val%3=b.val%3 := by decide
    exact aux w v hc
  · intro h; funext X; ext i j
    rw [entry_char,entry_char]
    have aux : ∀ a b:Fin 15, ∀ m:Fin 5, a.val%3=b.val%3 →
      ((5*m.val+5)*a.val)%15=((5*m.val+5)*b.val)%15 := by decide
    have hw : ∃ m:Fin 5,weight i j=5*m.val+5 := by unfold weight; split <;> split
                                                       <;> first | exact ⟨0,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨4,rfl⟩
    obtain ⟨m,hm⟩:=hw; rw [hm, (root_mod _ _).mpr (aux w v m h)]
theorem five_lifts (w:Fin 15) : (Finset.univ.filter (fun v:Fin 15=>v.val%3=w.val%3)).card=5 := by fin_cases w <;> decide
end FW
