import PairFourier5
open scoped BigOperators
noncomputable section
namespace S5
def bright (A:Mask) (x:ℝ) (j:I) := if j=aff A 0 then 1+x else 1
theorem brightGe (A:Mask) (x:ℝ) (hx:0≤x) (j:I) : 1≤bright A x j := by
 unfold bright; split <;> linarith
theorem brpol (A:Mask) (hc:count A=2) (z:ℂ) (x:ℝ) (k:I) :
 pol (fun j=>phaseStep A z (bright A x) (aff A j)) k = vn z x (L k) := by
 rw [pols]; simp only [phaseStep,step,(affOK A).2.2.2 hc,bright]
 have inj (j:I) : aff A j=aff A 0 ↔ j=0 := @Function.Injective.eq_iff _ _ (aE A) (aE A).injective j 0
 norm_num [inj,vn,← pairL,pairs]; ring
theorem brprice (A:Mask) (hc:count A=2) (z:ℂ) (x:ℝ) :
 price A (phaseStep A z (bright A x))=J z x 0 0 := by
 rw [affPrice]; unfold mass J; simp_rw [brpol A hc]; simp [vn3]
theorem pBoundWitness : 1/2<p ∧ p<1 ∧ 1<h ∧ h<2 ∧ p*h=1 ∧ p+h=Real.sqrt 5 := by
 have hs:=Real.sq_sqrt (by norm_num:(0:ℝ)≤5)
 have h2:2<Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
 have h3:Real.sqrt 5<3 := by nlinarith [Real.sqrt_nonneg 5]
 unfold h p; refine ⟨by linarith,by linarith,by linarith,by linarith,by nlinarith,by ring⟩
theorem brightPSD (A:Mask) (hc:count A=2) (z:ℂ) (hz:‖z‖=1) (x:ℝ) (hx:0≤x)
 (hu:x≤p*(1-z.re)) (k:I) : ‖inv (phaseObs A z (bright A x)) k‖≤1 := by
 let f := phaseStep A z (bright A x)
 let V := inv (phaseObs A z (bright A x))
 have hf : f=fun j=>phaseObs A z (bright A x) j-synth reg j := by
  funext j; rw [regSynth]; unfold phaseObs; dsimp [f]; ring
 have hv : inv f k = V k-reg k := by rw [hf,invSub,invSynth]
 have hshape := shiftInv A f k
 rw [affineShift,brpol A hc] at hshape
 have hzd : z.re≤1 := by simpa [hz] using Complex.re_le_norm z
 have hzu : -1≤z.re := by have HH:=Complex.abs_re_le_norm z; rw [hz] at HH; exact (abs_le.mp HH).1
 have xd : x≤1-z.re := hu.trans <| by nlinarith [mul_nonneg (sub_nonneg.mpr pBoundWitness.2.1.le) (sub_nonneg.mpr hzd)]
 have xd2 : x≤2*p := hu.trans (by nlinarith [mul_nonneg (by linarith [pBoundWitness.1]:0≤p) (by linarith:0≤z.re+1)])
 rw [hv] at hshape
 change ‖V k‖≤1
 by_cases he:k=0
 · subst k; simp [reg,vn,L,Ezero,kE] at hshape
   have HH:=congrArg Complex.normSq hshape
   have hN:=Complex.sq_norm z; rw [hz] at hN
   have hV:=Complex.sq_norm (V 0)
   simp [Complex.normSq_apply] at HH hN hV
   have eqV : 25*‖V 0‖^2=25+x^2+(10-4*(1-z.re))*x-12*(1-z.re) := by
    have hr:=congrArg Complex.re hshape; have hi:=congrArg Complex.im hshape
    simp at hr hi
    have er:(V 0).re=(3+x+2*z.re)/5 := by linarith only [hr]
    have ei:(V 0).im=(2*z.im)/5 := by linarith only [hi]
    rw [hV,er,ei]; nlinarith only [hN]
   nlinarith [mul_nonneg hx (sub_nonneg.mpr xd),mul_nonneg hx (sub_nonneg.mpr hzd),norm_nonneg (V 0)]
 · obtain he' : kE A k≠0 := by
    intro H; apply he; apply (kE A).injective
    simpa [kE] using H
   have hh:=congrArg norm hshape
   simp [reg,he,Eunit,vn] at hh
   have huL : |L (kE A k)|≤h  := by
    simp only [L,if_neg he']; split
    · rw [abs_of_nonneg (by linarith [pBoundWitness.1]:0≤p)]; unfold h; linarith
    · rw [abs_neg,abs_of_nonneg (by linarith [pBoundWitness.2.2.1]:0≤h)]
   have hδ : ‖z-1‖≤2 := by have H:=norm_sub_le z 1; norm_num [hz] at H; exact H
   have B := norm_add_le (x:ℂ) ((L (kE A k):ℂ)*(z-1))
   simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx] at B
   have Hb:=mul_le_mul huL hδ (norm_nonneg _) (by linarith [pBoundWitness.2.2.1])
   have sum5b:2*p+2*h<5 := by
    have hs : Real.sqrt 5<5/2 := by nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ)≤5)]
    linarith [pBoundWitness.2.2.2.2.2]
   linarith only [hh,B,Hb,xd2,sum5b]
end S5
