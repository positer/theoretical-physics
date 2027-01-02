import PairKKT5
import PairEnd5
noncomputable section
open scoped BigOperators
namespace S5
theorem endpointMin : Min3 (-1) (2*p) := by
 intro X t y hX ht hy
 constructor
 · rw [Jend_at];exact Jend_lower X t y ht hy
 intro he; rw [Jend_at,Jend] at he
 have h1:=neg_le_abs (X-2*(2+t)+2*y)
 have h2:=neg_le_abs (X-p*(2+t)-h*y)
 have h3:=le_abs_self (X+h*(2+t)+p*y)
 have ha:=abs_nonneg (X-p*(2+t)-h*y)
 have a:0<2+p+2*h:=by linarith [p_pos,h_pos]
 have b:0< -2+h+2*p:=by unfold h; linarith [pBound.1]
 have ptt:=mul_nonneg a.le ht;have pyy:=mul_nonneg b.le hy
 have M: (2+p+2*h)*t+(-2+h+2*p)*y+|X-p*(2+t)-h*y|≤0:=by linarith only [h1,h2,h3,he]
 have t0:t=0:=by by_contra n;linarith only [M,pyy,ha,mul_pos a (lt_of_le_of_ne ht (Ne.symm n))]
 have y0:y=0:=by by_contra n;linarith only [M,ptt,ha,mul_pos b (lt_of_le_of_ne hy (Ne.symm n))]
 have ab:|X-p*(2+t)-h*y|=0:=by linarith only [M,ptt,pyy,ha]
 rw [abs_eq_zero] at ab; refine ⟨?_,t0,y0⟩; subst t y; linarith
theorem hd_of_im (z:ℂ) (hz:‖z‖=1) (hs:z.im≠0) : 0<1-z.re := by
 have h:=Complex.sq_norm z;rw [hz,Complex.normSq_apply] at h
 nlinarith [sq_pos_of_ne_zero hs,sq_nonneg (z.re-1)]
theorem theta_interior (z:ℂ) (hz:‖z‖=1) (hs:z.im≠0) :
 ∃! x:ℝ,0<x ∧ x<p*(1-z.re) ∧ station z.im (1-z.re) x=0 ∧ Min3 z x := by
 have hd:=hd_of_im z hz hs
 obtain ⟨x,⟨hx,hp,st⟩,uniq⟩:=station_exists hs hd
 refine ⟨x,⟨hx,hp,st,kkt z hz hs x hx hd st⟩,?_⟩
 intro y hy;exact uniq y ⟨hy.1,hy.2.1,hy.2.2.1⟩
theorem radius_unique (A:Mask) (r:I→ℝ) (hr:∀j,1≤r j) (x:ℝ)
 (hx:xvar A r=x) (ht:tvar A r=0) (hy:yvar A r=0) : r=bright A x := by
 have H0:r (aff A 0)=1+x:=by unfold xvar at hx; linarith
 have H1:r (aff A 1)=1:=by unfold tvar at ht; linarith [hr (aff A 1),hr (aff A 4)]
 have H4:r (aff A 4)=1:=by unfold tvar at ht; linarith [hr (aff A 1),hr (aff A 4)]
 have H2:r (aff A 2)=1:=by unfold yvar at hy; linarith [hr (aff A 2),hr (aff A 3)]
 have H3:r (aff A 3)=1:=by unfold yvar at hy; linarith [hr (aff A 2),hr (aff A 3)]
 have inj (j:I) : aff A j=aff A 0 ↔ j=0 := @Function.Injective.eq_iff _ _ (aE A) (aE A).injective j 0
 funext j; obtain ⟨b,hb⟩:=(aE A).surjective j; change aff A b=j at hb; subst j
 have cases5 : ∀j:I,j=0∨j=1∨j=2∨j=3∨j=4 := by decide
 rcases cases5 b with rfl|rfl|rfl|rfl|rfl <;> norm_num [bright,inj,H0,H1,H2,H3,H4]
def fee (C:I→ℂ):ℝ:=∑k:I,‖C k-reg k‖
def inRay (A:Mask) (z:ℂ) (C:I→ℂ) (r:I→ℝ):Prop := ∀j,synth C j=phaseObs A z r j
def rayOK (A:Mask) (z:ℂ) (C:I→ℂ):Prop := (∀k,‖C k‖≤1) ∧ ∃r:I→ℝ,(∀j,1≤r j)∧inRay A z C r
def midCoef (A:Mask) (z:ℂ) (x:ℝ) := inv (phaseObs A z (bright A x))
theorem ray_eq (A:Mask) (z:ℂ) (C:I→ℂ) (r:I→ℝ) (hr:inRay A z C r) :
 price A (phaseStep A z r) = 5*fee C := by
 have h:(fun j=>synth C j-1)=phaseStep A z r := by funext j;rw [hr]; unfold phaseObs;ring
 rw [←h];exact cost_spect A C
theorem mid_ok (A:Mask) (hc:count A=2) (z:ℂ) (hz:‖z‖=1) (x:ℝ) (hx:0≤x) (hu:x≤p*(1-z.re)) :
 rayOK A z (midCoef A z x) :=
 ⟨brightPSD A hc z hz x hx hu,⟨bright A x,brightGe A x hx,fun j=>synthInv (phaseObs A z (bright A x)) j⟩⟩
theorem mid_fee (A:Mask) (hc:count A=2) (z:ℂ) (x:ℝ) : fee (midCoef A z x)=J z x 0 0/5 := by
 have H:=ray_eq A z (midCoef A z x) (bright A x) (fun j=>synthInv (phaseObs A z (bright A x)) j)
 rw [brprice A hc] at H;linarith
theorem band_low (A:Mask) (hc:count A=2) (z:ℂ) (x:ℝ) (H:Min3 z x) (C:I→ℂ) (r:I→ℝ)
 (hr:∀j,1≤r j) (hC:inRay A z C r) :
 J z x 0 0/5≤fee C ∧ (fee C=J z x 0 0/5 → r=bright A x ∧ C=midCoef A z x) := by
 obtain ⟨hx,ht,hy⟩:=vars_ge A r hr
 obtain ⟨h1,h2⟩:=H _ _ _ hx ht hy
 have h3:=pairLower A hc z r;rw [ray_eq A z C r hC] at h3
 constructor
 ·linarith only [h1,h3]
 intro he; obtain ⟨ha,hb,hd⟩:=h2 (by linarith only [h1,h3,he])
 have er:=radius_unique A r hr x ha hb hd;refine ⟨er,?_⟩
 funext k;rw [←invSynth C k];unfold midCoef;congr 1; funext j;rw [hC,er]
theorem band_min (A:Mask) (hc:count A=2) (z:ℂ) (hz:‖z‖=1) (x:ℝ) (hx:0≤x) (hu:x≤p*(1-z.re)) (H:Min3 z x) :
 IsLeast {v:ℝ|∃C,rayOK A z C ∧ v=fee C} (J z x 0 0/5) := by
 refine ⟨⟨midCoef A z x,mid_ok A hc z hz x hx hu,(mid_fee A hc z x).symm⟩,?_⟩
 rintro v ⟨C,⟨_,r,hr,he⟩,rfl⟩;exact (band_low A hc z x H C r hr he).1
end S5
