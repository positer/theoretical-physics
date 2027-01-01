import CalBlockRead
noncomputable section
namespace CalShear
open PhaseLC RetainedLC SignedLC ClockLC PulseLC RawSection
open scoped BigOperators

def posB (x l : Bool) (φ : ℕ→ℝ) (g T : ℝ) (h : Disp) (j : ℕ) :=
 (1/40:ℂ)*dsplit (if x then ax2 else ax1) (sgn l) j T g h*cis ((sgn l:ℝ)*φ j)
def negc (m : Mode) : Mode := (-m.1,-m.2)
def filter (ok : Prop) [Decidable ok] (x : ℂ) := if ok then x else 0
def blockSpectrum (φ : ℕ→ℝ) (g T : ℝ) (h : Disp) (j : ℕ) (m : Mode) (l : ℤ) :=
 (if (0,0)=m ∧ l=0 then 1 else 0)+
 ∑ x : Bool, ∑ w : Bool,
    (filter ((if x then ax2 else ax1)=m ∧ sgn w=l) (posB x w φ g T h j) +
    filter (negc (if x then ax2 else ax1)=m ∧ -(sgn w)=l) (star (posB x w φ g T h j)))

theorem cstar (t : ℝ) : star (cis t)=cis (-t) := by
  rw [cis_euler,cis_euler,Real.sin_neg,Real.cos_neg]
  simp only [star_add,star_mul,Complex.star_def,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]; ring

theorem select (A B : Prop) [Decidable A] [Decidable B] (a : ℂ) :
    (if A then a else 0)*(if B then 1 else 0)=filter (A∧B) a := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA,hB,filter]

set_option maxHeartbeats 500000 in
theorem block_formula (P : ℕ→ℝ) (g T : ℝ) (h : Disp) (j : ℕ) (m : Mode) (l : ℤ) (hl : angular l) :
 bg (whole P g T h) T j m l =
  let E := lcEnergy (spinB defaultL) (radialB T freq) g 0 g h (0,0) (1/2)
  ∑ i : Blocks,
   let fw := (cfun P i /40)*cis (-(j*T)*(E (emb baxis (i,true))-E (emb baxis (i,false))))
   (if (0,0)=m ∧ l=0 then (2/40:ℂ) else 0)+
   filter (baxis i=m ∧ signedL defaultL i=l) fw+
   filter (negc (baxis i)=m ∧ -(signedL defaultL i)=l) (star fw) := by
  let E := lcEnergy (spinB defaultL) (radialB T freq) g 0 g h (0,0) (1/2)
  let Y (i : Blocks) (a : Bool) := emb baxis (i,a)
  let F := fun i a j' b => amplitude (kernel (cfun P)) E (j*T) (0,0) m (Y i a) (Y j' b) *
       exactMask l (spinB defaultL) (fun _ _=>1) (j',b) (i,a)
  change y _ _ _ _ _ _ = _
  rw [unaliased _ _ _ (by change (0:ℕ)<3; decide) _ _ _ (narrowB P g T h l hl)]
  simp only [integral,whole,supp,Finset.sum_map]
  change (∑ x : Label, ∑ y : Label, F x.1 x.2 y.1 y.2)=_
  rw [blocksum F (by intro i a j' b hij; simp [F,amplitude,kernel,Y,hij,ite_mul])]
  apply Finset.sum_congr rfl; intro i _
  let d := E (Y i true)-E (Y i false)
  have rev : cis (-(j*T)*(E (Y i false)-E (Y i true))) =
      star (cis (-(j*T)*d)) := by rw [cstar]; congr 1; dsimp [d]; ring
  have sdiff : spinB defaultL (i,true)-spinB defaultL (i,false)=signedL defaultL i := by
    cases hi : defaultL i <;> simp [hi,spinB,signedL]
  have rdiff : spinB defaultL (i,false)-spinB defaultL (i,true) = -signedL defaultL i := by linarith
  let fw := cfun P i /40 * cis (-(j*T)*d)
  have cz : cis 0=1 := by simp [cis]
  have diag (a : Bool) : F i a i a = if (0,0)=m ∧ l=0 then (1/40:ℂ) else 0 := by
    cases a <;> simp only [F,amplitude,Y,emb_at,kernel,ite_true,block,exactMask,sub_self,
         dotDisp,mul_zero,add_zero,sub_zero,ite_false,neg_zero,cz,mul_one,select,(eq_comm (a:=(0:ℤ)) (b:=l)),filter]
  have fw' : F i true i false = filter (baxis i=m ∧ signedL defaultL i=l) fw := by
    simp only [F,amplitude,Y,emb_at,kernel,ite_true,block,exactMask,sdiff,sub_zero,fw,d,
      dotDisp,mul_zero,add_zero,ite_false,Bool.false_eq_true,Prod.mk.eta,select,neg_mul]
  have rv' : F i false i true = filter (negc (baxis i)=m ∧ -(signedL defaultL i)=l) (star fw) := by
    simp only [F,amplitude,Y,emb_at,kernel,ite_true,block,exactMask,rdiff,zero_sub,
      dotDisp,mul_zero,add_zero,sub_zero,ite_false,Bool.false_eq_true,Prod.mk.eta,select,neg_mul]
    change filter _ (star (cfun P i)/40 * cis (-((j*T)*(E (Y i false)-E (Y i true))))) = filter _ (star fw)
    rw [←neg_mul]
    rw [rev]; congr 1
    unfold fw; simp [star_mul,mul_comm]
  rw [diag,diag,fw',rv']
  change _ = _ + filter _ fw + filter _ (star fw)
  split_ifs <;> ring
end CalShear
