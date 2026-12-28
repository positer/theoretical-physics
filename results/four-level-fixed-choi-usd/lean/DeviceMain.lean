import GateCert
namespace Nielsen.Witness
open Matrix
open scoped Matrix
noncomputable section
/-- Four-dimensional physical device with fixed maximally entangled Choi probes.
The numerical outputs are the known ordered-word joint-USD formulae; not a definition of a POVM. -/
def GateSpectrum (r p q:ℝ):Prop :=
 ∃(z:ℂ) (a b c:ℝ) (A B C:Gate4),
 Aᴴ*A=1 ∧ Bᴴ*B=1 ∧ Cᴴ*C=1 ∧ (colM A B C)ᴴ*colM A B C=circ z ∧
 Complex.normSq z=r^2 ∧ (z^3).im≠0 ∧ 0<a ∧ a<b ∧ b<c ∧
 min (a*b) ((2*a^2+b*c)/3)=p ∧ a*b*c=q ∧
 ∀s:ℝ, (((colM A B C)ᴴ*colM A B C)-(s:ℂ) • (1:Matrix (Fin 3) (Fin 3) ℂ)).det=
 (((a-s)*(b-s)*(c-s):ℝ):ℂ)
theorem gateSpectrumOfPt {r c:ℝ}(P:Pt r c):GateSpectrum r (A2 r c) (Q3 r c):=by
 obtain ⟨z,a,b,A,B,C,H⟩:=gram_factors P
 exact ⟨z,a,b,c,A,B,C,H⟩
theorem allRadiusFixedChoi {r:ℝ}(hr:0<r)(hu:r<1/2):
 ∃p q p' q':ℝ,GateSpectrum r p q ∧ GateSpectrum r p' q' ∧ p'<p ∧ q<q':=by
 obtain ⟨x,y,px,py,_,hp,hq⟩:=allRadius hr hu
 exact ⟨_,_,_,_,gateSpectrumOfPt px,gateSpectrumOfPt py,hp,hq⟩
#print axioms gateSpectrumOfPt
#print axioms allRadiusFixedChoi
end
end Nielsen.Witness
