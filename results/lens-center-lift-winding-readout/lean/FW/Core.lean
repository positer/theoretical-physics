import FW.Restricted
set_option autoImplicit false
noncomputable section
open Complex
namespace FW
theorem same_center_lifts (w v:Fin 15) (h:w.val%3=v.val%3) :
    ∃ phase:ℂ, phase^5=1 ∧ U w.val=phase • U v.val := by
  let b:=2*w.val+13*v.val
  refine ⟨ζ^b,?_,?_⟩
  · rw [←pow_mul,primitive.pow_eq_one_iff_dvd]
    have H :∀ w v:Fin 15,w.val%3=v.val%3→15∣(2*w.val+13*v.val)*5 := by decide
    exact H _ _ h
  · rw [U,U,←Matrix.diagonal_smul]; apply congrArg Matrix.diagonal;funext i
    change ζ^((if i.val<3 then 2 else 12)*w.val)=ζ^b*ζ^((if i.val<3 then 2 else 12)*v.val)
    rw [←pow_add,root_mod]
    have H :∀ w v:Fin 15,∀j:Bool,w.val%3=v.val%3→
       ((if j then 2 else 12)*w.val)%15=(2*w.val+13*v.val+(if j then 2 else 12)*v.val)%15 := by decide
    split
    · exact H _ _ true h
    · exact H _ _ false h
theorem controlled_overlap {R:Type*} [Fintype R] (a b:Fin 5×R→ℂ) (k:ℕ)
    (h:energy a+energy b=1) :
    ip a a+ip (loop 5 k b) (loop 8 k b)=(1-(energy b:ℂ))+(energy b:ℂ)*z^k := by
  have b1 (x:Fin 5×R→ℂ) (v:ℂ):ip x (v • x)=v*ip x x := by
    unfold ip; simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j _;ring
  rw [loop8,b1,ip_self,ip_self,loop_energy,mul_comm (z^k)]
  have H:=congrArg (fun t:ℝ=>(t:ℂ)) h
  push_cast at H; linear_combination H
/-- Mixed input on the restricted two-arm geometry, with an arbitrary untouched neutral register. -/
theorem uniform_mixed {S O J:Type*} [Fintype S] [Fintype O] [Fintype J] (D:Detector S O)
    (a b:J→S→ℂ) (p:J→ℝ) (hp:∀i,0≤p i) (ht:∑i,p i=1) (hn:∀i,energy (a i)+energy (b i)=1) (k:ℕ) :
    ∑ i,p i*(uniformRead D (a i) (b i) 5 k-uniformRead D (a i) (b i) 8 k)≤‖delta k‖/2 := by
  calc _ ≤ ∑ i,p i*(‖delta k‖/2) := Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (uniform_upper _ _ _ (hn i) _) (hp i))
       _ = _ := by rw [←Finset.sum_mul,ht,one_mul]
end FW
