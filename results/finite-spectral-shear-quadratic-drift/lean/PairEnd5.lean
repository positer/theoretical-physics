import PairWitness5
noncomputable section
namespace S5
theorem Jend (X t y:ℝ) : J (-1) X t y =
 |X-2*(2+t)+2*y|+2*|X-p*(2+t)-h*y|+2*|X+h*(2+t)+p*y| := by
 have H (k:I): ‖vn3 (-1) X t y k‖=|X-L k*(2+t)+M k*y| := by
  have he: vn3 (-1) X t y k=((X-L k*(2+t)+M k*y:ℝ):ℂ) := by unfold vn3 vn; push_cast; ring
  rw [he,Complex.norm_real,Real.norm_eq_abs]
 rw [J,sum5]; simp only [H]
 norm_num [M,L,show (2:I)*3=1 by decide,show (2:I)*4=3 by decide,show (2:I)*2=4 by decide]; ring
theorem Jend_lower (X t y:ℝ) (ht:0≤t) (hy:0≤y) : 2*(2+p+2*h)≤J (-1) X t y := by
 rw [Jend]
 have h1:=neg_le_abs (X-2*(2+t)+2*y)
 have h2:=neg_le_abs (X-p*(2+t)-h*y)
 have h3:=le_abs_self (X+h*(2+t)+p*y)
 have a:0≤2+p+2*h:=by linarith [pBoundWitness.1,pBoundWitness.2.2.1]
 have b:0≤ -2+h+2*p:=by unfold h; linarith [pBoundWitness.1]
 nlinarith only [h1,h2,h3,abs_nonneg (X-p*(2+t)-h*y),mul_nonneg a ht,mul_nonneg b hy]
theorem Jend_at : J (-1) (2*p) 0 0=2*(2+p+2*h) := by
 rw [Jend]; ring_nf
 have u:2*p-4≤0:=by linarith [pBoundWitness.2.1]
 have v:0≤2*p+2*h:=by linarith [pBoundWitness.1,pBoundWitness.2.2.1]
 simp only [abs_of_nonpos (by linarith only [u]: -4+p*2≤0),abs_of_nonneg (by linarith only [v]:0≤p*2+h*2),abs_zero]; ring
theorem endpoint_const : 2*(2+p+2*h)=5*(1+3/Real.sqrt 5) := by
 unfold h p
 have hh:=Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)
 field_simp [(Real.sqrt_pos.mpr (by norm_num:(0:ℝ)<5)).ne']; nlinarith
end S5
