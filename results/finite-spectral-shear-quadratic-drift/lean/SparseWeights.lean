import SwitchLower
noncomputable section
namespace Sparse
open PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC
def mask (n : Bool) : Finset (Fin 5) := if n then {0,2,3,4} else {0,1,2,4}
def phaseSum {R : Type*} [Ring R] (n : Bool) (x : Fin 5 → R) : R :=
 if n then -x 0+6*x 2-8*x 3+3*x 4 else -3*x 0+8*x 1-6*x 2+x 4
def freqW (n : Bool) : ℝ := if n then 24 else 16
theorem weighted_lift (n : Bool) (z : Fin 5 → ℝ) (a b d y α : ℝ)
 (h : ∀ j∈mask n, ∃ (E : ℝ) (t : ℤ), |E|≤α ∧ z j=pol a b d j+enc (code n) y j+E+(t:ℝ)*(2*Real.pi)) :
 ∃ (τ : ℝ) (t : ℤ), |τ|≤18*α ∧ phaseSum n z=freqW n*y+τ+(t:ℝ)*(2*Real.pi) := by
 cases n
 · obtain ⟨E0,t0,e0,h0⟩:=h 0 (by decide)
   obtain ⟨l0,u0⟩:=abs_le.mp e0
   obtain ⟨E1,t1,e1,h1⟩:=h 1 (by decide)
   obtain ⟨l1,u1⟩:=abs_le.mp e1
   obtain ⟨E2,t2,e2,h2⟩:=h 2 (by decide)
   obtain ⟨l2,u2⟩:=abs_le.mp e2
   obtain ⟨E4,t4,e4,h4⟩:=h 4 (by decide)
   obtain ⟨l4,u4⟩:=abs_le.mp e4
   refine ⟨(-3)*E0+(8)*E1+(-6)*E2+(1)*E4,(-3)*t0+(8)*t1+(-6)*t2+(1)*t4,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
   simp only [phaseSum,freqW,Bool.false_eq_true,ite_false,h0,h1,h2,h4]
   norm_num [pol,enc,SwitchLC.code]; push_cast; ring
 · obtain ⟨E0,t0,e0,h0⟩:=h 0 (by decide)
   obtain ⟨l0,u0⟩:=abs_le.mp e0
   obtain ⟨E2,t2,e2,h2⟩:=h 2 (by decide)
   obtain ⟨l2,u2⟩:=abs_le.mp e2
   obtain ⟨E3,t3,e3,h3⟩:=h 3 (by decide)
   obtain ⟨l3,u3⟩:=abs_le.mp e3
   obtain ⟨E4,t4,e4,h4⟩:=h 4 (by decide)
   obtain ⟨l4,u4⟩:=abs_le.mp e4
   refine ⟨(-1)*E0+(6)*E2+(-8)*E3+(3)*E4,(-1)*t0+(6)*t2+(-8)*t3+(3)*t4,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
   simp only [phaseSum,freqW,ite_true,h0,h2,h3,h4]
   norm_num [pol,enc,SwitchLC.code]; push_cast; ring
theorem fine_refine (n : Bool) (X y W τ α : ℝ) (t : ℤ) (ht : |τ|≤18*α)
 (hW : W=freqW n*y+τ+(t:ℝ)*(2*Real.pi)) (hc : Near X y (amp n (2*α))) (small : α<Real.pi/60) :
 Near (X-pr (freqW n*X-W)/freqW n) y (amp n α) := by
 obtain ⟨k,hk⟩:=hc
 obtain ⟨ta,tb⟩:=abs_le.mp ht
 obtain ⟨ka,kb⟩:=abs_le.mp hk
 refine ⟨k,?_⟩
 cases n <;> simp only [amp,freqW,Bool.false_eq_true,ite_false,ite_true] at *
 · let x := (16:ℝ)*(X-y-k*Real.pi)-τ
   have hsmall : |x|<Real.pi := abs_lt.mpr ⟨by dsimp [x]; linarith,by dsimp [x]; linarith⟩
   have h : 16*X-W=x+((8*k-t:ℤ):ℝ)*(2*Real.pi) := by rw [hW]; dsimp [x]; push_cast; ring
   rw [h,pr_shift,principal_small hsmall]
   dsimp [x]; exact abs_le.mpr ⟨by linarith,by linarith⟩
 · let x := (24:ℝ)*(X-y-k*Real.pi)-τ
   have hsmall : |x|<Real.pi := abs_lt.mpr ⟨by dsimp [x]; linarith,by dsimp [x]; linarith⟩
   have h : 24*X-W=x+((12*k-t:ℤ):ℝ)*(2*Real.pi) := by rw [hW]; dsimp [x]; push_cast; ring
   rw [h,pr_shift,principal_small hsmall]
   dsimp [x]; exact abs_le.mpr ⟨by linarith,by linarith⟩
#print axioms weighted_lift
#print axioms fine_refine
end Sparse
