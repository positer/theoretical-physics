import FW.Effects
set_option autoImplicit false
noncomputable section
open Complex
namespace FW
def phaseState {S:Type*} (x:S→ℂ) (k:S→ℕ) (a:ℕ) := fun s=>ζ^(a*k s)*x s
def sector {S:Type*} (x:S→ℂ) (k:S→ℕ) (w:ℕ) (i:Fin 5) := path x k w i
def mprob {S O:Type*} [Fintype S] [Fintype O] (E:Effect S O) (x:S→ℂ) (k:S→ℕ) (w:ℕ) :=
    average E (sector x k w 0) (sector x k w 3)
theorem sectors {S:Type*} (x:S→ℂ) (k:S→ℕ) :
  sector x k 5 0=phaseState x k 10 ∧ sector x k 5 3=phaseState x k 0 ∧
  sector x k 8 0=phaseState x k 1 ∧ sector x k 8 3=phaseState x k 6 := by
  have h (a b n:ℕ) (h:a%15=b%15) : (ζ^a)^n=ζ^(b*n) := by rw [(root_mod a b).mpr h,pow_mul]
  refine ⟨?_,?_,?_,?_⟩ <;> funext s <;> apply congrArg (fun v:ℂ=>v*x s)
  · exact h (2*5) 10 _ rfl
  · exact h (12*5) 0 _ rfl
  · exact h (2*8) 1 _ rfl
  · exact h (12*8) 6 _ rfl
theorem phase_norm {S:Type*} [Fintype S] (x:S→ℂ) (k:S→ℕ) (a:ℕ) : energy (phaseState x k a)=energy x := by
  simp [energy,phaseState,normSq_mul,←Complex.sq_norm (ζ^_),norm_pow,root_unit]
def moment {S:Type*} [Fintype S] (x:S→ℂ) (k:S→ℕ) (a:ℕ) := ∑ s,(normSq (x s):ℂ)*ζ^(a*k s)
theorem phase_inner {S:Type*} [Fintype S] (x:S→ℂ) (k:S→ℕ) (a b j:ℕ) (h:(j+a)%15=b%15) :
    ip (phaseState x k a) (phaseState x k b)=moment x k j := by
  unfold ip moment; apply Finset.sum_congr rfl; intro s _
  have h1 := (root_mod (j+a) b).mpr h
  have hh : ζ^(b*k s)=ζ^(j*k s)*ζ^(a*k s) := by rw [pow_mul, ←h1,←pow_mul,add_mul,pow_add]
  rw [phaseState,phaseState,hh,star_mul,Complex.normSq_eq_conj_mul_self]
  have h2 := conj_eq_inv (ζ^(a*k s)) (by simp [norm_pow,root_unit])
  calc _ = (ζ^(a*k s)*star (ζ^(a*k s)))*(star (x s)*x s*ζ^(j*k s)) := by ring
       _ = _ := by rw [h2,one_mul]; rfl
theorem physical_three_zeros {S O:Type*} [Fintype S] [Fintype O] (x:S→ℂ) (k:S→ℕ)
    (E:Effect S O) (hn:energy x=1) (h:mprob E x k 5 - mprob E x k 8=1) :
    moment x k 1=0 ∧ moment x k 6=0 ∧ moment x k 11=0 := by
  obtain ⟨st,sd,tt,td⟩:=sectors x k
  unfold mprob at h; rw [st,sd,tt,td] at h
  obtain ⟨_,c1,c2,c3⟩:=average_perfect E _ _ _ _ (by rwa [phase_norm]) (by rwa [phase_norm]) (by rwa [phase_norm]) (by rwa [phase_norm]) h
  rw [phase_inner _ _ _ _ 11 (by decide)] at c1
  rw [phase_inner _ _ _ _ 1 (by decide)] at c2
  rw [phase_inner _ _ _ _ 6 (by decide)] at c3
  exact ⟨c2,c3,c1⟩
end FW
