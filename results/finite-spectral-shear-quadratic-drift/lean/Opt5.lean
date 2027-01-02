import Root5
noncomputable section
open scoped BigOperators
namespace S5
def inv (f : I→ℂ) (k:I) := (∑ j,f j*E (k*j))/5
def shifted (A:Mask) (f:I→ℂ) (k:I) := ∑ j,f j*E (idx A k j)
def price (A:Mask) (f:I→ℂ) := ∑ k,‖shifted A f k‖
theorem shiftInv (A:Mask) (f:I→ℂ) (k:I) : 5*inv f k=shifted A f k*E (k*pick A) := by
 unfold inv shifted
 rw [Finset.sum_mul, mul_div_cancel₀ _ (by norm_num: (5:ℂ) ≠ 0)]
 apply Finset.sum_congr rfl; intro j _
 rw [mul_assoc,←Eadd]; have hid : idx A k j + k*pick A = k*j := by unfold idx; rw [mul_sub,sub_add_cancel]
 rw [hid]
theorem priceInv (A:Mask) (f:I→ℂ) : price A f = 5*(∑ k,‖inv f k‖) := by
 unfold price; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
 have h:=congrArg norm (shiftInv A f k); simpa [norm_mul,Eunit] using h.symm
theorem activeCases (A:Mask) (j:I) : active A j=0 ∨ active A j=1 := by unfold active; split <;> simp
def step (A:Mask) (z:ℂ) (r:I→ℝ) (j:I) : ℂ := (active A j:ℂ)*((r j:ℂ)*z-1)
theorem priceUnit (A:Mask) (z:ℂ) : price A (step A z (fun _=>1))=‖z-1‖*T A := by
 have h (k:I) : shifted A (step A z (fun _=>1)) k=(z-1)*rk A k := by
  unfold shifted step; simp only [Complex.ofReal_one,one_mul]; rw [← rows, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _; ring
 unfold price; simp_rw [h,norm_mul,Complex.norm_real,Real.norm_eq_abs]; rw [←Finset.mul_sum,sumrk]
theorem radial (z:ℂ) (hz : ‖z‖=1) (X Y:ℝ) (hX:0≤X) (hY:X≤Y) :
 X*‖z-1‖≤‖(Y:ℂ)*z-X‖ := by
 have hs := Complex.sq_norm z
 have hN := Complex.sq_norm ((Y:ℂ)*z-X)
 have hD := Complex.sq_norm (z-1)
 rw [hz] at hs
 simp [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im] at hs hN hD
 have hh : ‖(Y:ℂ)*z-X‖^2 = (Y-X)^2 + X*Y*‖z-1‖^2 := by
  rw [hD,hN]; linear_combination (X*Y-Y^2)*hs
 have ht : (X*‖z-1‖)^2≤‖(Y:ℂ)*z-X‖^2 := by
  rw [hh]; nlinarith [sq_nonneg (Y-X),mul_nonneg (mul_nonneg hX (sub_nonneg.mpr hY)) (sq_nonneg ‖z-1‖)]
 nlinarith [norm_nonneg ((Y:ℂ)*z-X),mul_nonneg hX (norm_nonneg (z-1))]
theorem minimum (A:Mask) (z:ℂ) (hz:‖z‖=1) (r:I→ℝ) (hr:∀j,active A j=1 → 1≤r j) :
 ‖z-1‖*T A≤price A (step A z r) := by
 let w (j:I) : ℝ := active A j * gj A j
 have wh (j:I) : 0≤w j := by rcases activeCases A j with h|h <;> simp [w,h,gpos A j] 
 have inc (j:I) : w j ≤ r j * w j := by
  rcases activeCases A j with h|h
  · simp [w,h]
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right (hr j h) (wh j)
 let Y := ∑ j,r j*w j
 have wx : ∑j,w j=T A := sumgj A
 have wx₀ : 0≤T A := wx ▸ Finset.sum_nonneg (fun j _=>wh j)
 have wy : T A≤Y := wx ▸ Finset.sum_le_sum (fun j _=>inc j)
 let f := step A z r
 have equality : (∑ k,(sign A k:ℂ)*shifted A f k)=(Y:ℂ)*z-(T A:ℝ) := by
  unfold shifted; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have inner (j:I) : (∑ k,(sign A k:ℂ)*(f j*E (idx A k j)))=f j*(gj A j :ℝ) := by
   rw [←cols A j,Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
  simp_rw [inner]; rw [←wx]; dsimp [Y]; push_cast; rw [Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro j _; simp only [w,f,step]; push_cast; ring
 have sgn (k:I) : ‖(sign A k:ℂ)‖=1 := by rcases sgcase A k with h|h <;> simp [h]
 have hb := norm_sum_le Finset.univ (fun k=>(sign A k:ℂ)*shifted A f k)
 rw [equality] at hb; simp only [norm_mul,sgn,one_mul] at hb
 rw [mul_comm]; exact (radial z hz _ _ wx₀ wy).trans hb
end S5
