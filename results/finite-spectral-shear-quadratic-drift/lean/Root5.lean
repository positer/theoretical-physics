import SigData
import TwirlRoot
import PhaseLC
noncomputable section
open RetainedLC PhaseLC
namespace S5
theorem root_eq : zeta 5 = cis (2*Real.pi/5) := by unfold cis zeta; congr 1; push_cast; ring
def E (i : I) : ℂ := zeta 5 ^ (i.val)
theorem Eunit (i : I) : ‖E i‖=1 := by simp [E,norm_pow,(zeta_primitive 5 (by decide)).norm'_eq_one (by decide)]
theorem Eadd (i j : I) : E (i+j)=E i*E j := by
 rw [E,E,E,←pow_add, pow_eq_pow_mod (i.val+j.val) (zeta_primitive 5 (by decide)).pow_eq_one]
 rfl
def u := Real.sin (2*Real.pi/5)
def v := Real.sin (4*Real.pi/5)
theorem Etable (i : I) : E i=(evalR (a i) (b i):ℂ)+((c i:ℂ)*u+(d i:ℂ)*v)*Complex.I := by
 have hss := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
 have h1 : Real.cos (2*Real.pi/5)=(Real.sqrt 5-1)/4 := by
  rw [show 2*Real.pi/5=2*(Real.pi/5) by ring,Real.cos_two_mul,Real.cos_pi_div_five]; nlinarith
 have h2 : Real.cos (4*Real.pi/5)=-(1+Real.sqrt 5)/4 := by
  rw [show 4*Real.pi/5=Real.pi-Real.pi/5 by ring,Real.cos_pi_sub,Real.cos_pi_div_five]; ring
 have he (j : ℕ) : zeta 5 ^ j = cis (j * (2*Real.pi/5)) := by
  rw [root_eq]; unfold cis; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
 have h3 := Eadd (2:I) (3:I)
 have h4 := Eadd (1:I) (4:I)
 have h30 : E 3 = star (E 2) := by
  have hh : E 2 * E 3=1 := h3.symm.trans (show E ((2:I)+3)=1 by norm_num [E])
  have hn := Eunit (2:I)
  have hh' := Complex.mul_conj' (E 2); rw [hn] at hh'
  apply mul_left_cancel₀ (a := E 2) (by rw [←norm_ne_zero_iff,hn]; norm_num)
  exact hh.trans (by simpa only [one_pow,Complex.ofReal_one,Complex.star_def] using hh'.symm)
 have h40 : E 4 = star (E 1) := by
  have hh : E 1 * E 4=1 := h4.symm.trans (show E ((1:I)+4)=1 by norm_num [E])
  have hn := Eunit (1:I)
  have hh' := Complex.mul_conj' (E 1); rw [hn] at hh'
  apply mul_left_cancel₀ (a := E 1) (by rw [←norm_ne_zero_iff,hn]; norm_num)
  exact hh.trans (by simpa only [one_pow,Complex.ofReal_one,Complex.star_def] using hh'.symm)
 have e1 : E 1 = ((Real.sqrt 5-1)/4:ℝ) + (u:ℂ)*Complex.I := by
  unfold E; rw [he,cis_euler]; norm_num [u,h1]
 have e2 : E 2 = (-(1+Real.sqrt 5)/4:ℝ) + (v:ℂ)*Complex.I := by
  unfold E; rw [he,cis_euler]; norm_num [show 2*(2*Real.pi/5)=4*Real.pi/5 by ring,h2,v]
 have cases5 : ∀ i : I, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
 rcases cases5 i with rfl|rfl|rfl|rfl|rfl
 · norm_num [E,evalR,a,b,c,d]
 · rw [e1]; norm_num [evalR,a,b,c,d]; ring
 · rw [e2]; norm_num [evalR,a,b,c,d]; ring
 · rw [h30,e2]; norm_num [evalR,a,b,c,d,Complex.star_def]; ring
 · rw [h40,e1]; norm_num [evalR,a,b,c,d,Complex.star_def]; ring
end S5
namespace S5
open scoped BigOperators
theorem wsum (w : I→ℤ) (p : I→I) (hc : ∑ i,w i*c (p i)=0) (hd : ∑ i,w i*d (p i)=0):
 (∑ i,(w i:ℂ)*E (p i))=(evalR (∑ i,w i*a (p i)) (∑ i,w i*b (p i)):ℂ) := by
 have h1 : (∑ i,(w i:ℂ)*(c (p i):ℂ))=0 := by exact_mod_cast hc
 have h2 : (∑ i,(w i:ℂ)*(d (p i):ℂ))=0 := by exact_mod_cast hd
 simp_rw [Etable,evalR]
 push_cast
 simp only [mul_add,Finset.sum_add_distrib,div_eq_mul_inv,
   ←mul_assoc,←Finset.sum_mul,h1,h2,zero_mul,add_zero]
def rk (A : Mask) (k : I) := evalR (row A k a) (row A k b)
def gj (A : Mask) (j : I) := evalR (col A j a) (col A j b)
theorem rows (A : Mask) (k : I) : ∑ j, (active A j:ℂ)*E (idx A k j) = (rk A k:ℂ) :=
 wsum (active A) _ ((certificate A).1 k).1 ((certificate A).1 k).2.1
theorem cols (A : Mask) (j : I) : ∑ k, (sign A k:ℂ)*E (idx A k j) = (gj A j:ℂ) :=
 wsum (sign A) _ ((certificate A).2.1 j).1 ((certificate A).2.1 j).2.1
theorem signR (A : Mask) (k : I) : 0 ≤ (sign A k:ℝ)*rk A k := by
 have hh := evalpos (((certificate A).1 k).2.2)
 unfold evalR at hh; push_cast at hh
 unfold rk evalR; linarith only [hh]
theorem gpos (A : Mask) (j : I) (h : active A j=1) : 0 ≤ gj A j :=
 evalpos (((certificate A).2.1 j).2.2 h)
theorem sgcase (A : Mask) (k : I) : sign A k=1 ∨ sign A k= -1 := by unfold sign; split <;> simp
theorem absrk (A : Mask) (k : I) : |rk A k|=(sign A k:ℝ)*rk A k := by
 have hh := signR A k
 rcases sgcase A k with h|h <;> simp [h] at hh ⊢
 · exact hh
 · exact hh
def T (A : Mask) := evalR (valA (count A)) (valB (count A))
theorem sumrk (A : Mask) : ∑ k, |rk A k|=T A := by
 simp_rw [absrk]; unfold T; rw [←(certificate A).2.2.1,←(certificate A).2.2.2]
 unfold rk evalR obj; push_cast
 simp only [mul_add,Finset.sum_add_distrib,div_eq_mul_inv,←mul_assoc,←Finset.sum_mul]
theorem sumgj (A : Mask) : (∑ j,(active A j:ℝ)*gj A j)=T A := by
 rw [←sumrk]; simp_rw [absrk]; unfold rk gj evalR
 unfold row col; push_cast
 simp only [mul_add,Finset.sum_add_distrib,div_eq_mul_inv,Finset.mul_sum,←mul_assoc,←Finset.sum_mul]
 congr 2 <;> first | (rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring) | (congr 1; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring)
end S5
