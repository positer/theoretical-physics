import DeviceMain
namespace Nielsen.Integrate
open Matrix Nielsen.Witness
open scoped Matrix
noncomputable section
theorem sorted3 {a b c x y z:ℝ} (ab:a<b) (bc:b<c) (xy:x≤y) (yz:y≤z)
 (h:∀ s:ℝ,(a-s)*(b-s)*(c-s)=(x-s)*(y-s)*(z-s)):
 a=x ∧ b=y ∧ c=z:=by
 have rt (s:ℝ)(e:s=a ∨ s=b ∨ s=c):x=s ∨ y=s ∨ z=s:=by
   have v:=h s
   rcases e with e|e|e <;> subst s <;> simpa [mul_eq_zero,sub_eq_zero,or_assoc] using v.symm
 rcases rt a (Or.inl rfl) with A|A|A <;>
  rcases rt b (Or.inr (Or.inl rfl)) with B|B|B <;>
   rcases rt c (Or.inr (Or.inr rfl)) with C|C|C <;> (first | exact ⟨A.symm,B.symm,C.symm⟩ | exfalso; linarith)

theorem parent_det_unit {r p q:ℝ}(G:GateSpectrum r p q) :
 ∃ A B C:Gate4, Aᴴ*A=1 ∧ Bᴴ*B=1 ∧ Cᴴ*C=1 ∧ IsUnit ((colM A B C)ᴴ*colM A B C).det :=by
 obtain ⟨z,a,b,c,A,B,C,hA,hB,hC,_,_,_,ha,ab,bc,_,_,det⟩:=G
 refine ⟨A,B,C,hA,hB,hC,?_⟩
 have ee:((colM A B C)ᴴ*colM A B C).det=((a*b*c:ℝ):ℂ):=by simpa using det 0
 rw [ee,isUnit_iff_ne_zero]
 exact_mod_cast (mul_pos (mul_pos ha (ha.trans ab)) ((ha.trans ab).trans bc)).ne'
#print axioms sorted3
#print axioms parent_det_unit
end
end Nielsen.Integrate
