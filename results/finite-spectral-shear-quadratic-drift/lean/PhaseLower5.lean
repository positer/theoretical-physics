import Opt5
noncomputable section
open scoped BigOperators
namespace S5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem complsign : ∀ A:Mask, count A≠0 → count A≠2 → ∀j:I, active A j=0 →
 pos (-(col A j a)) (-(col A j b)) := by decide +kernel
theorem cmpNonpos (A:Mask) (hn:count A≠0) (h₂:count A≠2) (j:I) (h:active A j=0) : gj A j≤0 := by
 have H := evalpos (complsign A hn h₂ j h)
 unfold evalR at H; push_cast at H; unfold gj evalR; linarith only [H]
def phaseStep (A:Mask) (z:ℂ) (r:I→ℝ) (j:I) : ℂ :=
 step A z r j+(1-(active A j:ℂ))*((r j:ℂ)-1)
theorem phaseUnit (A:Mask) (z:ℂ) : phaseStep A z (fun _=>1)=step A z (fun _=>1) := by
 funext j; simp [phaseStep]
theorem radial2 (z:ℂ) (hz:‖z‖=1) {T X Y:ℝ} (hT:0≤T) (hX:T≤X) (hY:T≤Y) :
 T*‖z-1‖ ≤ ‖(Y:ℂ)*z-X‖ := by
 have hs := Complex.sq_norm z
 have hN := Complex.sq_norm ((Y:ℂ)*z-X)
 have hD := Complex.sq_norm (z-1)
 rw [hz] at hs
 simp [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im] at hs hN hD
 have hh : ‖(Y:ℂ)*z-X‖^2 = (Y-X)^2 + X*Y*‖z-1‖^2 := by
  rw [hD,hN]; linear_combination (X*Y-Y^2)*hs
 have hxy : T*T≤X*Y := mul_le_mul hX hY hT (hT.trans hX)
 have ht : (T*‖z-1‖)^2≤‖(Y:ℂ)*z-X‖^2 := by
  rw [hh]; nlinarith [sq_nonneg (Y-X),mul_nonneg (sub_nonneg.mpr hxy) (sq_nonneg ‖z-1‖)]
 nlinarith [norm_nonneg ((Y:ℂ)*z-X),mul_nonneg hT (norm_nonneg (z-1))]
theorem weighted (A:Mask) (f:I→ℂ) : ‖∑j:I,f j*(gj A j:ℝ)‖≤ price A f := by
 have equality : (∑ k,(sign A k:ℂ)*shifted A f k)=∑ j,f j*(gj A j:ℝ) := by
  unfold shifted; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [←cols A j,Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
 have sgn (k:I) : ‖(sign A k:ℂ)‖=1 := by rcases sgcase A k with h|h <;> simp [h]
 have hb := norm_sum_le Finset.univ (fun k=>(sign A k:ℂ)*shifted A f k)
 rw [equality] at hb; simpa only [price,norm_mul,sgn,one_mul] using hb
theorem phaseLow (A:Mask) (z:ℂ) (hz:‖z‖=1) (r:I→ℝ) (hr:∀j,1≤r j) (h₂:count A≠2) :
 ‖z-1‖*T A ≤ price A (phaseStep A z r) := by
 by_cases hn:count A=0
 · simp [T,hn,evalR,valA,valB]; unfold price; exact Finset.sum_nonneg (fun _ _=>norm_nonneg _)
 let w (j:I) : ℝ := active A j * gj A j
 let v (j:I) : ℝ := (1-active A j)*(r j-1)*gj A j
 have wh (j:I) : 0≤w j := by rcases activeCases A j with h|h <;> simp [w,h,gpos A j]
 have vh (j:I) : v j ≤ 0 := by
  rcases activeCases A j with h|h
  · simpa [v,h] using mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hr j)) (cmpNonpos A hn h₂ j h)
  · simp [v,h]
 let Y := ∑ j,r j*w j
 let X := T A - ∑j,v j
 have wx : ∑j,w j=T A := sumgj A
 have wx₀ : 0≤T A := wx ▸ Finset.sum_nonneg (fun j _=>wh j)
 have wy : T A≤Y := wx ▸ Finset.sum_le_sum (fun j _=>by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hr j) (wh j))
 have xh : T A≤X := by
  have hv := Finset.sum_nonpos (s:=Finset.univ) (fun j _=>vh j); dsimp [X]; linarith
 have equality : (∑ j,phaseStep A z r j * (gj A j:ℝ))=(Y:ℂ)*z-X := by
  dsimp [X,Y]; rw [←wx]; push_cast; rw [Finset.sum_mul]
  rw [sub_sub_eq_add_sub,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro j _
  simp only [w,v,phaseStep,step]; push_cast; ring
 have hh:=weighted A (phaseStep A z r)
 rw [equality] at hh; rw [mul_comm]; exact (radial2 z hz wx₀ xh wy).trans hh
end S5
