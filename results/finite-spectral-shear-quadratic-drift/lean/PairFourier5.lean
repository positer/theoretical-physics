import PairGeom5
import PhaseAll5
noncomputable section
open scoped BigOperators
namespace S5
theorem sum5 {α : Type*} [AddCommMonoid α] (f:I→α) :
 ∑ j:I,f j = f 0+(f 1+(f 2+(f 3+f 4))) := by simp [Fin.sum_univ_succ]
theorem powDiag : ∀ k:I, (k*0=0 ∧ k*1=k ∧ k*2=2*k ∧ k*3= -(2*k) ∧ k*4= -k ∧ 2*(-k)= -(2*k)) := by decide
theorem pols (f:I→ℂ) (k:I) : pol f k=f 0+f 1*E k+f 2*E (2*k)+f 3*E (-(2*k))+f 4*E (-k) := by
 rcases powDiag k with ⟨h0,h1,h2,h3,h4,_⟩
 rw [pol,sum5,h0,h1,h2,h3,h4,Ezero]; ring
theorem reflected (f:I→ℂ) (k:I) : (pol f k+pol f (-k))/2 =
 f 0+((f 1+f 4)/2)*(L k:ℝ)+((f 2+f 3)/2)*(M k:ℝ) := by
 simp only [pols,(powDiag k).2.2.2.2.2,M,←pairL,pairs,neg_neg]; ring
def vn (z:ℂ) (x l:ℝ) : ℂ := x+(l:ℂ)*(z-1)
def vn3 (z:ℂ) (x t y:ℝ) (k:I):ℂ :=
 vn z x (L k)+(L k:ℝ)*(t:ℂ)*z+(M k:ℝ)*(y:ℂ)
def J (z:ℂ) (x t y:ℝ) := ∑k:I,‖vn3 z x t y k‖
def xvar (A:Mask) (r:I→ℝ) := r (aff A 0)-1
def tvar (A:Mask) (r:I→ℝ) := (r (aff A 1)+r (aff A 4))/2-1
def yvar (A:Mask) (r:I→ℝ) := (r (aff A 2)+r (aff A 3))/2-1
theorem vars_ge (A:Mask) (r:I→ℝ) (hr:∀j,1≤r j) :
 0≤xvar A r ∧ 0≤tvar A r ∧ 0≤yvar A r := by
 unfold xvar tvar yvar; constructor
 · linarith [hr (aff A 0)]
 constructor <;> linarith [hr (aff A 1),hr (aff A 2),hr (aff A 3),hr (aff A 4)]
theorem pairStep (A:Mask) (hc:count A=2) (z:ℂ) (r:I→ℝ) (k:I) :
 let f:=fun j=>phaseStep A z r (aff A j)
 (pol f k+pol f (-k))/2 = vn3 z (xvar A r) (tvar A r) (yvar A r) k := by
 dsimp only; rw [reflected]; simp only [phaseStep,step,(affOK A).2.2.2 hc]
 norm_num [vn3,vn,xvar,tvar,yvar]; ring
theorem pairLower (A:Mask) (hc:count A=2) (z:ℂ) (r:I→ℝ) :
 J z (xvar A r) (tvar A r) (yvar A r) ≤ price A (phaseStep A z r) := by
 let f:=fun j=>phaseStep A z r (aff A j)
 have ea (k:I) : ‖vn3 z (xvar A r) (tvar A r) (yvar A r) k‖ ≤ (‖pol f k‖+‖pol f (-k)‖)/2 := by
  rw [←pairStep A hc, norm_div]; norm_num; exact div_le_div_of_nonneg_right (norm_add_le (pol f k) (pol f (-k))) (by norm_num)
 have negSum : ∑ k:I,‖pol f (-k)‖ = mass f := by
  unfold mass; exact Equiv.sum_comp (Equiv.neg I) (fun k=>‖pol f k‖)
 have su := Finset.sum_le_sum (s:=Finset.univ) (fun k _=>ea k)
 rw [affPrice]; change J z _ _ _ ≤ mass f
 unfold J; convert su using 1
 have hf (v:I→ℝ) : (∑k,v k/2)=(∑k,v k)/2 := by simp [div_eq_mul_inv,Finset.sum_mul]
 rw [hf,Finset.sum_add_distrib,negSum]; unfold mass; ring
end S5
