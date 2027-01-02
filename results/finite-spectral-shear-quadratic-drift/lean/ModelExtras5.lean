import PairReceipt5
noncomputable section
open scoped BigOperators
open RetainedLC CalShear PhaseLC
namespace S5
theorem forty : Fintype.card Label=40 := by decide
theorem block_char (a u:ℂ) :
 (CalShear.block a true true-u)*(CalShear.block a false false-u)-
 CalShear.block a true false*CalShear.block a false true=(1-u)^2-((‖a‖^2:ℝ):ℂ) := by
 simp only [block,Complex.star_def,Complex.mul_conj',Complex.ofReal_pow];ring
theorem block_roots (a:ℂ) (u:ℂ) :
 (1-u)^2-((‖a‖^2:ℝ):ℂ)=0 ↔ u=1+(‖a‖:ℂ) ∨ u=1-(‖a‖:ℂ) := by
 rw [Complex.ofReal_pow,sub_eq_zero,sq_eq_sq_iff_eq_or_eq_neg]
 constructor
 · rintro (H|H)
   · right;linear_combination -H
   · left;linear_combination -H
 · rintro (rfl|rfl)
   · right;ring
   · left;ring
def inv5 (a:I):I:=if a=1 then 1 else if a=2 then 3 else if a=3 then 2 else 4
def amap (a b j:I):I:=a*j+b
def back (a b j:I):I:=inv5 a*(j-b)
theorem affinCert : ∀ a:I,a≠0→∀b:I,(∀j:I,back a b (amap a b j)=j ∧ amap a b (back a b j)=j)∧
 (∀k j:I,k*back a b j=(inv5 a*k)*j+(-((inv5 a*k)*b))) := by decide +kernel
def affE (a:I) (ha:a≠0) (b:I):I≃I :=
 ⟨amap a b,back a b,fun j=>((affinCert a ha b).1 j).1,fun j=>((affinCert a ha b).1 j).2⟩
theorem affineDFT (f:I→ℂ) (a:I) (ha:a≠0) (b k:I):
 inv (fun j=>f (a*j+b)) k=E (-((inv5 a*k)*b))*inv f (inv5 a*k) := by
 unfold inv
 rw [←((affE a ha b).symm.sum_comp (fun j=>f (a*j+b)*E (k*j)))]
 simp only [affE,Equiv.symm_mk,Equiv.coe_fn_mk]
 change (∑j:I,f (amap a b (back a b j))*E (k*back a b j))/5=_
 simp only [(affinCert a ha b).1, (affinCert a ha b).2,Eadd]
 rw [mul_div_assoc',Finset.mul_sum];congr 1;apply Finset.sum_congr rfl;intro j _;ring
theorem betaExplicit (z:ℂ) (x l:ℝ) : beta z x l =
 (x-l*(1-z.re))/Real.sqrt ((x-l*(1-z.re))^2+(l*z.im)^2) := by
 rw [beta,vnre,Complex.norm_def,Complex.normSq_apply,vnre,vnim];ring_nf
theorem eqStation (z:ℂ) (x:ℝ) : station z.im (1-z.re) x=
 beta z x 2+2*beta z x p+2*beta z x (-h) := by
 rw [bpos _ _ _ (by norm_num),bpos _ _ _ p_pos,bneg];rfl
theorem phase_chord (t:ℝ) : ‖cis t-1‖=2*|Real.sin (t/2)| := by
 have hn:=Complex.sq_norm (cis t-1)
 have er:(cis t).re=Real.cos t:= by rw [cis_euler];simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]
 have ei:(cis t).im=Real.sin t:= by rw [cis_euler];simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add]
 simp only [Complex.normSq_apply,Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,sub_zero,er,ei] at hn
 have h1:=Real.sin_sq_add_cos_sq t
 have h2:=Real.cos_two_mul (t/2)
 rw [show 2*(t/2)=t by ring] at h2
 have h3:=Real.sin_sq_add_cos_sq (t/2)
 have h4:=sq_abs (Real.sin (t/2))
 nlinarith only [hn,h1,h2,h3,h4,norm_nonneg (cis t-1),abs_nonneg (Real.sin (t/2))]
end S5
