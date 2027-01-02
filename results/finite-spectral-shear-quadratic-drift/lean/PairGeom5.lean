import DFT5
open scoped BigOperators
noncomputable section
namespace S5
def stride (A:Mask) : I := if active A (pick A+1)=1 then 1 else 2
def ist (A:Mask) : I := if active A (pick A+1)=1 then 1 else 3
def aff (A:Mask) (j:I) := pick A+stride A*j
def unAff (A:Mask) (j:I) := ist A*(j-pick A)
set_option maxRecDepth 30000 in
theorem affOK : ∀ (A:Mask), (∀j:I, unAff A (aff A j)=j ∧ aff A (unAff A j)=j) ∧
 (∀k:I,ist A*(stride A*k)=k ∧ stride A*(ist A*k)=k) ∧
 (∀j k:I, idx A k (aff A j)=(stride A*k)*j) ∧
 (count A=2 → ∀j:I, active A (aff A j) = if j=1∨j=4 then 1 else 0) := by decide +kernel
def aE (A:Mask) : I ≃ I := ⟨aff A,unAff A,fun j=>((affOK A).1 j).1,fun j=>((affOK A).1 j).2⟩
def kE (A:Mask) : I ≃ I := ⟨fun j=>stride A*j,fun j=>ist A*j,fun j=>((affOK A).2.1 j).1,fun j=>((affOK A).2.1 j).2⟩
def pol (f:I→ℂ) (k:I):ℂ := ∑j,f j*E (k*j)
def mass (f:I→ℂ):ℝ := ∑k,‖pol f k‖
theorem affPrice (A:Mask) (f:I→ℂ) : price A f=mass (fun j=>f (aff A j)) := by
 have hr (k:I) : shifted A f k=pol (fun j=>f (aff A j)) (kE A k) := by
  unfold shifted pol; rw [←(aE A).sum_comp (fun j=>f j*E (idx A k j))]
  simp only [aE, kE, Equiv.coe_fn_mk, (affOK A).2.2.1]
 unfold price mass; simp_rw [hr]; exact (kE A).sum_comp (fun k=>‖pol (fun j=>f (aff A j)) k‖)
def p : ℝ := (Real.sqrt 5-1)/2
def h : ℝ := p+1
def L (k:I) : ℝ := if k=0 then 2 else if k=1∨k=4 then p else -h
def M (k:I) : ℝ := L (2*k)
def pairs (k:I) : ℂ := E k+E (-k)
theorem pairL (k:I) : pairs k=(L k:ℝ) := by
 have cases5 : ∀j:I,j=0∨j=1∨j=2∨j=3∨j=4 := by decide
 rcases cases5 k with rfl|rfl|rfl|rfl|rfl <;> unfold pairs <;> simp only [show -(0:I)=0 by decide,show -(1:I)=4 by decide,show -(2:I)=3 by decide, show -(3:I)=2 by decide,show -(4:I)=1 by decide] <;> simp_rw [Etable]
 <;> norm_num [evalR,L,p,h,a,b,c,d] <;> push_cast <;> ring
theorem affineShift (A:Mask) (f:I→ℂ) (k:I):shifted A f k=pol (fun j=>f (aff A j)) (kE A k) := by
 unfold shifted pol; rw [←(aE A).sum_comp (fun j=>f j*E (idx A k j))]
 simp only [aE, kE, Equiv.coe_fn_mk, (affOK A).2.2.1]
end S5
