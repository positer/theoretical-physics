import Opt5

noncomputable section
open scoped BigOperators
open RetainedLC PhaseLC
namespace S5
def synth (C : I→ℂ) (j:I) := ∑ k,C k*E (-(k*j))
def reg (k:I) : ℂ := if k=0 then 1 else 0
theorem Ezero : E 0=1 := by norm_num [E]
theorem regSynth (j:I) : synth reg j=1 := by simp [synth,reg,Ezero,ite_mul]
theorem invSub (f g : I→ℂ) (k:I) : inv (fun j=>f j-g j) k=inv f k-inv g k := by
 simp [inv,sub_mul,Finset.sum_sub_distrib,sub_div]
theorem Emul (i j:I) : E (i*j)=(E i)^j.val := by
 rw [E,E,←pow_mul,pow_eq_pow_mod (i.val*j.val) (zeta_primitive 5 (by decide)).pow_eq_one]
 rfl
theorem Eneg (i:I) : E (-i)=(E i)⁻¹ := by
 apply (eq_inv_of_mul_eq_one_left ?_)
 rw [←Eadd,neg_add_cancel,Ezero]
theorem kernel (i:I) : ∑ j:I,E (i*j)=if i=0 then 5 else 0 := by
 simp_rw [Emul]; rw [Fin.sum_univ_eq_sum_range _ 5]
 have h:=cyclic_character_sum 5 (by decide) (i.val:ℤ)
 rw [zpow_natCast] at h; unfold E
 rw [h]; congr 1
 by_cases e : i=0
 · subst i; simp
 · have hn := i.isLt
   have hi : i.val≠0 := by intro he; apply e; exact Fin.ext he
   have : ¬(5:ℤ)∣ (i.val:ℤ) := by omega
   simp [this,e]
theorem invSynth (C:I→ℂ) (k:I) : inv (synth C) k=C k := by
 unfold inv synth; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
 have H (i:I) (j:I) : (C i*E (-(i*j)))*E (k*j)=C i*E ((k-i)*j) := by
  rw [mul_assoc,←Eadd,sub_mul,sub_eq_add_neg,add_comm (-(i*j))]
 simp_rw [H,←Finset.mul_sum,kernel]
 have h (i:I) : (k-i=0) ↔ i=k := by rw [sub_eq_zero,eq_comm]
 simp [h,mul_ite]
theorem synthInv (f:I→ℂ) (j:I) : synth (inv f) j=f j := by
 unfold synth inv
 simp_rw [div_mul_eq_mul_div,Finset.sum_mul]
 have factor (v:I→ℂ) : (∑ k:I,v k/5)=(∑k:I,v k)/5 := by simp [div_eq_mul_inv,Finset.sum_mul]
 rw [factor,Finset.sum_comm]
 have H (i:I) (k:I) : (f i*E (k*i))*E (-(k*j))=f i*E ((i-j)*k) := by
  rw [mul_assoc,←Eadd,sub_mul,sub_eq_add_neg,mul_comm k i,mul_comm k j]
 simp_rw [H,←Finset.mul_sum,kernel]
 simp [sub_eq_zero,mul_ite]
end S5
