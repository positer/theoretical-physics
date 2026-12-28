import PhasePermutation
import GaugePhysical
namespace Nielsen.PhaseSpectrum
open Matrix Finset Nielsen.Cyclic Nielsen.CyclicOperational Nielsen.Discriminate Nielsen.Triangle
open scoped Matrix ComplexOrder
set_option maxHeartbeats 600000
variable {α:Type*} [Fintype α] [DecidableEq α]
theorem rephase_unit (T:Matrix α L ℂ) (u:L→ℂ) (hu:∀ i,‖u i‖=1) (hi:IsUnit (Tᴴ*T).det):
 IsUnit ((rephase T u)ᴴ*rephase T u).det := by
 have hn(i:L):u i≠0 := by intro H;have k:=hu i;rw [H,norm_zero] at k;norm_num at k
 have h:rephase T u=T*(diagonal u) := by ext i j;simp [rephase,Matrix.mul_diagonal,mul_comm]
 rw [h,Matrix.conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Tᴴ,Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose,Matrix.det_diagonal]
 simp [isUnit_iff_ne_zero,Finset.prod_ne_zero_iff,hn,isUnit_iff_ne_zero.mp hi]
theorem noRootBelowZero (T:Matrix α L ℂ) (hi:IsUnit (Tᴴ*T).det) (s:ℝ)
 (hr:((Tᴴ*T)-(s:ℂ) • (1:Matrix L L ℂ)).det=0):0<s := by
 by_contra! H
 have a:=Matrix.posSemidef_conjTranspose_mul_self T
 have pd:=a.posDef_iff_det_ne_zero.mpr (isUnit_iff_ne_zero.mp hi)
 have h0:0≤(-(s:ℂ)) := by exact_mod_cast (neg_nonneg.mpr H)
 have hh:((- (s:ℂ)) • (1:Matrix L L ℂ)).PosSemidef:= (Matrix.PosSemidef.one).smul h0
 have pp:=pd.add_posSemidef hh
 have hn:=pp.posSemidef.posDef_iff_det_ne_zero.mp pp
 apply hn;simpa only [neg_smul,sub_eq_add_neg] using hr
/-- From an arbitrary finite independently prepared equal-fidelity triple, no preselected
gauge and no sorted Fourier-coordinate hypothesis. The characteristic determinant is
given in the gauge equivalent parent, and Tests is the ORIGINAL physical POVM task. -/
theorem allParents (T:Matrix α L ℂ) (hn:∀ i,(Tᴴ*T) i i=1)
 (h1:‖(Tᴴ*T) 1 2‖=‖(Tᴴ*T) 0 1‖) (h2:‖(Tᴴ*T) 2 0‖=‖(Tᴴ*T) 0 1‖) (hi:IsUnit (Tᴴ*T).det) :
 ∃ (u:L→ℂ) (z:ℂ) (a b c:ℝ),
 (∀ i,‖u i‖=1) ∧ z^3=(Tᴴ*T) 0 1*(Tᴴ*T) 1 2*(Tᴴ*T) 2 0 ∧
 (rephase T u)ᴴ*rephase T u=Matrix.of (g z (star z)) ∧
 a+b+c=3 ∧ a*b+b*c+c*a=3*(1-Complex.normSq z) ∧ 0<a ∧ a≤b ∧ b≤c ∧
 (∀ s:ℂ, ((rephase T u)ᴴ*rephase T u - s • (1:Matrix L L ℂ)).det=((a:ℂ)-s)*(b-s)*(c-s)) ∧
 Nielsen.LoopPaper.Tests T (min (a*b) ((2*a^2+b*c)/3)) (a*b*c) := by
 obtain ⟨z,u,zu,hu,hg⟩:=Nielsen.GaugePhysical.canonical T hn h1 h2
 let x:=1+2*z.re;let y:=1-z.re+Real.sqrt 3*z.im;let v:=1-z.re-Real.sqrt 3*z.im
 obtain ⟨tr,inv,se⟩:=coordinates z
 change x+y+v=3 at tr;change edge x y v=z at inv;change x*y+y*v+v*x=_ at se
 obtain ⟨a,b,c,ab,bc,pr⟩:=sortable x y v
 have ts:=pr.total.trans tr
 have det (s:ℂ) : ((rephase T u)ᴴ*rephase T u - s • (1:Matrix L L ℂ)).det=((a:ℂ)-s)*(b-s)*(c-s) := by
   rw [hg,←inv,charDet x y v tr];cases pr <;> ring
 have sec:a*b+b*c+c*a=3*(1-Complex.normSq z) := by rw [←se];cases pr <;> ring
 have hunit:=rephase_unit T u hu hi
 have ap:0<a := noRootBelowZero (rephase T u) hunit a (by rw [det];ring)
 obtain ⟨p2,p3⟩:=minRows a b c ts ap.le ab bc
 have r2 : minimum z false=min (a*b) ((2*a^2+b*c)/3):=by rw [←inv,minPerm pr tr,p2]
 have r3 : minimum z true=a*b*c:=by rw [←inv,minPerm pr tr,p3]
 obtain ⟨⟨pick2,upper2⟩,⟨pick3,upper3⟩⟩:=products _ z hg hunit
 rw [r2] at pick2 upper2;rw [r3] at pick3 upper3
 have transf:=Nielsen.GaugePhysical.invariance T u hu
 exact ⟨u,z,a,b,c,hu,zu,hg,ts,sec,ap,ab,bc,det,⟨((transf _).1.mp pick2),
   (fun p h=>upper2 p ((transf p).1.mpr h))⟩,((transf _).2.mp pick3),(fun p h=>upper3 p ((transf p).2.mpr h))⟩
end Nielsen.PhaseSpectrum
