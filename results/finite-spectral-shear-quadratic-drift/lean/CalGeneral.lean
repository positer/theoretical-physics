import CalBlockSpectrum
noncomputable section
namespace CalShear
open PhaseLC RetainedLC SignedLC ClockLC PulseLC RawSection
open scoped BigOperators
def blockDevice (c : Blocks→ℂ) (hc : ∀b, ‖c b‖≤1) (g T : ℝ) (h : Disp) : Device Label :=
 {whole (fun _=>0) g T h with ρ:=blockState baxis c hc}
set_option maxHeartbeats 500000 in
theorem general_formula (c : Blocks→ℂ) (hc : ∀b,‖c b‖≤1) (g T : ℝ) (h : Disp) (j : ℕ) (m : Mode) (l : ℤ) (hl : angular l) :
 bg (blockDevice c hc g T h) T j m l =
  let E := lcEnergy (spinB defaultL) (radialB T freq) g 0 g h (0,0) (1/2)
  ∑ i : Blocks,
   let fw := (c i /40)*cis (-(j*T)*(E (emb baxis (i,true))-E (emb baxis (i,false))))
   (if (0,0)=m ∧ l=0 then (2/40:ℂ) else 0)+
   filter (baxis i=m ∧ signedL defaultL i=l) fw+
   filter (negc (baxis i)=m ∧ -(signedL defaultL i)=l) (star fw) := by
  let E := lcEnergy (spinB defaultL) (radialB T freq) g 0 g h (0,0) (1/2)
  let Y (i : Blocks) (a : Bool) := emb baxis (i,a)
  let F := fun i a j' b => amplitude (kernel (c)) E (j*T) (0,0) m (Y i a) (Y j' b) *
       exactMask l (spinB defaultL) (fun _ _=>1) (j',b) (i,a)
  change y _ _ _ _ _ _ = _
  have hN : narrow (blockDevice c hc g T h) l := narrowB (fun _=>0) g T h l hl
  rw [unaliased _ _ _ (by change (0:ℕ)<3; decide) _ _ _ hN]
  simp only [integral,blockDevice,whole,supp,Finset.sum_map]
  change (∑ x : Label, ∑ y : Label, F x.1 x.2 y.1 y.2)=_
  rw [blocksum F (by intro i a j' b hij; simp [F,amplitude,kernel,Y,hij,ite_mul])]
  apply Finset.sum_congr rfl; intro i _
  let d := E (Y i true)-E (Y i false)
  have rev : cis (-(j*T)*(E (Y i false)-E (Y i true))) =
      star (cis (-(j*T)*d)) := by rw [cstar]; congr 1; dsimp [d]; ring
  have sdiff : spinB defaultL (i,true)-spinB defaultL (i,false)=signedL defaultL i := by
    cases hi : defaultL i <;> simp [hi,spinB,signedL]
  have rdiff : spinB defaultL (i,false)-spinB defaultL (i,true) = -signedL defaultL i := by linarith
  let fw := c i /40 * cis (-(j*T)*d)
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
    change filter _ (star (c i)/40 * cis (-((j*T)*(E (Y i false)-E (Y i true))))) = filter _ (star fw)
    rw [←neg_mul]
    rw [rev]; congr 1
    unfold fw; simp [star_mul,mul_comm]
  rw [diag,diag,fw',rv']
  change _ = _ + filter _ fw + filter _ (star fw)
  split_ifs <;> ring
end CalShear
