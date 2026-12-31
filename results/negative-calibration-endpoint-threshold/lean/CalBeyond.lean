import CalExact
namespace CalLaw
open UniformTag
noncomputable section
-- Pair a fixed small but strictly positive nuisance with the right endpoint.
def lo : ℝ := 1/500
def aa : ℝ := -(poly lo)/248832
def bb : ℝ := 31/248832
def zrat : ℝ := (5/6)/(1-lo/2)
theorem numeric : 0<aa ∧ 0<bb ∧ 0<zrat ∧ 0≤lo ∧ lo≤1/3 := by norm_num [aa,bb,zrat,lo,poly]
theorem low_atom (f : W 3 → ℝ) (hf : valid f) :
    aa/12 * sumW 3 (inside f) ≤ regret 3 lo f := by
  rw [regret_eq,←sum_scale];apply sum_mono;intro w
  by_cases h : hit 3 w
  · rw [inside,if_pos h,gap_c _ _ h,loss];norm_num [aa,lo,poly] <;> ring_nf
  · rw [inside,if_neg h,mul_zero];exact loss_nonneg (hf w)
theorem base_pair (f : F 0) (hf : admissible f) :
    aa*bb ≤ bb*jreg 0 lo f + aa*jreg 0 (1/3) f := by
  have L := mul_le_mul_of_nonneg_left (low_atom _ (hf ())) numeric.2.1.le
  have H := mul_le_mul_of_nonneg_left (end1 _ (hf ())) numeric.1.le
  rw [base,base];dsimp [aa,bb,lo,poly] at *;linarith
theorem pair (m : ℕ) (f : F m) (hf : admissible f) :
    aa*bb*zrat^m ≤ bb*zrat^m*jreg m lo f + aa*jreg m (1/3) f := by
  induction m with
  | zero => simpa using base_pair f hf
  | succ m ih =>
    let f0 : F m := fun c=>f (false,c)
    let f1 : F m := fun c=>f (true,c)
    have h0 := mul_le_mul_of_nonneg_left (ih f0 (fun c=>hf (false,c))) (show 0≤zrat*(1-lo/2) by norm_num [zrat,lo])
    have h1 := mul_le_mul_of_nonneg_left (ih f1 (fun c=>hf (true,c))) (show 0≤zrat*(lo/2) by norm_num [zrat,lo])
    have hr := pos (1/3) (by norm_num) le_rfl f1 (fun c=>hf (true,c))
    rw [factor,factor,pow_succ]
    change aa*bb*(zrat^m*zrat) ≤ bb*(zrat^m*zrat)*((1-lo/2)*jreg m lo f0+lo/2*jreg m lo f1)+aa*((1-1/3/2)*jreg m (1/3) f0+1/3/2*jreg m (1/3) f1)
    norm_num [zrat,lo,aa,bb,poly] at h0 h1 hr ⊢
    linarith only [h0,h1,hr]
def twoBound (m : ℕ) := aa*(bb*zrat^m)/(aa+bb*zrat^m)
theorem all_lower (m : ℕ) (f : F m) (hf : admissible f) :
    twoBound m ≤ max (jreg m lo f) (jreg m (1/3) f) := by
  have b : 0<bb*zrat^m := mul_pos numeric.2.1 (pow_pos numeric.2.2.1 _)
  rw [twoBound,div_le_iff₀ (add_pos numeric.1 b)]
  have E := pair m f hf
  have h0 := mul_le_mul_of_nonneg_left (le_max_left (jreg m lo f) (jreg m (1/3) f)) b.le
  have h1 := mul_le_mul_of_nonneg_left (le_max_right (jreg m lo f) (jreg m (1/3) f)) numeric.1.le
  nlinarith only [E,h0,h1]
theorem reciprocal (m : ℕ) :
    (twoBound m)⁻¹=(1/aa)+(1-lo/2)^m/(bb*u m) := by
  have h1 : bb ≠ 0 := numeric.2.1.ne'
  have h2 : aa ≠ 0 := numeric.1.ne'
  unfold twoBound zrat u
  rw [show ((5/6:ℝ)/(1-lo/2))^m = ((5/6:ℝ)^m)/(1-lo/2)^m by exact div_pow ..]
  generalize hx : ((5/6:ℝ)^m)=x
  generalize hy : ((1-lo/2)^m)=y
  have x0 : x ≠ 0 := hx ▸ pow_ne_zero _ (by norm_num)
  have y0 : y ≠ 0 := hy ▸ pow_ne_zero _ (by norm_num [lo])
  rw [inv_div]
  field_simp [h1,h2,x0,y0] <;> ring
theorem krecip (m : ℕ) : (K m)⁻¹=248832/13+1/(bb*u m) := by
  unfold K q0 bb
  field_simp [(numbers m).1.ne', (numbers m).2.1.ne'];ring
theorem strict_after_seven (m : ℕ) (hm : 8≤m) : K m < twoBound m := by
  have hk : 0<K m := by unfold K q0;positivity [(numbers m).1,(numbers m).2.1]
  have ht : 0<twoBound m := by unfold twoBound;positivity [numeric.1,numeric.2.1,numeric.2.2.1]
  apply (inv_lt_inv₀ ht hk).1
  rw [reciprocal,krecip]
  have up : u m ≤ u 8 := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 5/6) (by norm_num) hm
  have vp : (1-lo/2)^m ≤ (1-lo/2)^8 := pow_le_pow_of_le_one (by norm_num [lo]) (by norm_num [lo]) hm
  have H : (bb*u 8)*(1/aa-248832/13) < 1-(1-lo/2)^8 := by norm_num [bb,u,aa,lo,poly]
  have posD : 0≤bb*(1/aa-248832/13) := by norm_num [bb,aa,lo,poly]
  have hU := mul_le_mul_of_nonneg_left up posD
  have hu : 0<bb*u m := mul_pos numeric.2.1 (numbers m).1
  rw [add_div',add_div'] <;> try exact hu.ne'
  apply (div_lt_div_iff_of_pos_right hu).2
  nlinarith only [H,hU,vp]
theorem nonsharp (m : ℕ) (hm : 8≤m) (f : F m) (hf : admissible f) :
    K m < max (jreg m lo f) (jreg m (1/3) f) :=
  (strict_after_seven m hm).trans_le (all_lower m f hf)
end
end CalLaw
