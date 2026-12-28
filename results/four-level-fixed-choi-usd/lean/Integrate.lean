import Intermediate
import PhasePermutation
namespace Nielsen.Integrate
open Matrix Nielsen.Witness Nielsen.Cyclic Nielsen.CyclicOperational Nielsen.PhaseSpectrum
open scoped Matrix
noncomputable section

theorem circ_is_public (z:ℂ):circ z=Matrix.of (g z (star z)):=by
 ext i j;fin_cases i <;> fin_cases j <;> rfl

def OperationalDevice (r p q:ℝ):Prop:=∃ (A B C:Gate4) (z:ℂ),
 Aᴴ*A=1 ∧ Bᴴ*B=1 ∧ Cᴴ*C=1 ∧
 (colM A B C)ᴴ*colM A B C=circ z ∧ Complex.normSq z=r^2 ∧ (z^3).im≠0 ∧ IsUnit ((colM A B C)ᴴ*colM A B C).det ∧
 Nielsen.LoopPaper.Tests (colM A B C) p q

theorem operationalOfSpectrum {r p q:ℝ} (G:GateSpectrum r p q):OperationalDevice r p q:=by
 obtain ⟨z,a,b,c,A,B,C,hA,hB,hC,gram,rad,im,ha,ab,bc,pv,qv,det⟩:=G
 let T:=colM A B C
 have gc:Tᴴ*T=Matrix.of (g z (star z)) := gram.trans (circ_is_public _)
 have hi:IsUnit (Tᴴ*T).det :=by
   have dz:=det 0
   have ee:(Tᴴ*T).det=((a*b*c:ℝ):ℂ):=by simpa [T] using dz
   rw [ee,isUnit_iff_ne_zero]
   exact_mod_cast (mul_pos (mul_pos ha (ha.trans ab)) ((ha.trans ab).trans bc)).ne'
 let x:=1+2*z.re
 let y:=1-z.re+Real.sqrt 3*z.im
 let v:=1-z.re-Real.sqrt 3*z.im
 obtain ⟨tr,ei,_⟩:=coordinates z
 change x+y+v=3 at tr
 change edge x y v=z at ei
 obtain ⟨aa,bb,cc,xy,yc,pr⟩:=sortable x y v
 have hp (s:ℝ):(a-s)*(b-s)*(c-s)=(aa-s)*(bb-s)*(cc-s):=by
   apply Complex.ofReal_injective
   rw [← det]
   change ((Tᴴ*T)-(s:ℂ) • (1:Matrix L L ℂ)).det=_
   rw [gc,←ei,charDet _ _ _ tr]
   push_cast
   cases pr <;> ring
 obtain ⟨e1,e2,e3⟩:=sorted3 ab bc xy yc hp
 subst aa;subst bb;subst cc
 have ts:=pr.total.trans tr
 obtain ⟨p2,p3⟩:=minRows a b c ts ha.le ab.le bc.le
 have r2:minimum z false=p:=by rw [←ei,minPerm pr tr,p2,pv]
 have r3:minimum z true=q:=by rw [←ei,minPerm pr tr,p3,qv]
 have t:=products T z gc hi
 exact ⟨A,B,C,z,hA,hB,hC,gram,rad,im,hi,by simpa only [Nielsen.LoopPaper.Tests,r2,r3] using t⟩

theorem actualFixedFourReversal {r:ℝ}(hr:0<r)(hu:r<1/2):
 ∃p q p' q':ℝ,OperationalDevice r p q ∧ OperationalDevice r p' q' ∧ p'<p ∧ q<q':=by
 obtain ⟨p,q,p',q',g,h,lt,lt'⟩:=allRadiusFixedChoi hr hu
 exact ⟨p,q,p',q',operationalOfSpectrum g,operationalOfSpectrum h,lt,lt'⟩

#print axioms circ_is_public
#print axioms sorted3
#print axioms operationalOfSpectrum
#print axioms actualFixedFourReversal
end
end Nielsen.Integrate
