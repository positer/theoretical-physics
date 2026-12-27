import PhaseSpectrum
namespace Nielsen.PhaseOrder
noncomputable def q (r s:ℝ) := s^3-3*s^2+3*(1-r^2)*s
noncomputable def A (r c:ℝ) := c^2-3*c+3*(1-r^2)
noncomputable def S (r a:ℝ) := a^2-a+(1-r^2)
structure Pt (r:ℝ) where
 a:ℝ
 b:ℝ
 c:ℝ
 ab:a≤b
 bc:b≤c
 sum:a+b+c=3
 snd:a*b+b*c+c*a=3*(1-r^2)
namespace Pt
noncomputable def D {r:ℝ} (p:Pt r) := p.a*p.b*p.c
noncomputable def P₂ {r:ℝ} (p:Pt r) := min (p.a*p.b) ((2*p.a^2+p.b*p.c)/3)
theorem identities {r:ℝ} (p:Pt r) :
 q r p.a=p.D ∧ q r p.c=p.D ∧ A r p.c=p.a*p.b ∧ S r p.a=(2*p.a^2+p.b*p.c)/3 ∧
 3*((p.c-1)^2-r^2)=(p.c-p.a)*(p.c-p.b) ∧ 3*((1-p.a)^2-r^2)=(p.b-p.a)*(p.c-p.a) ∧
 (p.b-p.a)^2=12*r^2-3*(p.c-1)^2 ∧ (p.c-p.b)^2=12*r^2-3*(1-p.a)^2 := by
 rcases p with ⟨a,b,c,_,_,hs,ht⟩
 simp only [q,D,A,S] 
 repeat' constructor <;> grind only
theorem bounds {r:ℝ} (p:Pt r) (hr:0≤r) :
 1-2*r≤p.a ∧ p.a≤1-r ∧ 1+r≤p.c ∧ p.c≤1+2*r := by
 obtain ⟨_,_,_,_,i1,i2,i3,i4⟩:=identities p
 have hac:=p.ab.trans p.bc
 have ac:0≤1-p.a := by linarith [p.sum,p.ab,hac]
 have cc:0≤p.c-1 := by linarith [p.sum,p.bc,hac]
 have au:(1-p.a)^2≤(2*r)^2 := by nlinarith only [i4,sq_nonneg (p.c-p.b)]
 have al:r^2≤(1-p.a)^2 := by nlinarith only [i2,mul_nonneg (sub_nonneg.mpr p.ab) (sub_nonneg.mpr hac)]
 have cl:r^2≤(p.c-1)^2 := by nlinarith only [i1,mul_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr p.bc)]
 have cu:(p.c-1)^2≤(2*r)^2 := by nlinarith only [i3,sq_nonneg (p.b-p.a)]
 have p2:0≤2*r:=by positivity
 have w1:=(sq_le_sq₀ ac p2).mp au;have w2:=(sq_le_sq₀ hr ac).mp al
 have w3:=(sq_le_sq₀ hr cc).mp cl;have w4:=(sq_le_sq₀ cc p2).mp cu
 exact ⟨by linarith,by linarith,by linarith,by linarith⟩
end Pt
theorem qRight {r x y:ℝ} (hr:0≤r) (hrx:1+r≤x) (xy:x<y) : q r x<q r y := by
 have e1:r≤x-1 := by linarith
 have e2:r<y-1 := by linarith
 have h1:= (sq_le_sq₀ hr (hr.trans e1)).mpr e1
 have h2:= (sq_lt_sq₀ hr (hr.trans e2.le)).mpr e2
 have h3:r*r≤(x-1)*(y-1) := mul_le_mul e1 e2.le hr (hr.trans e1)
 have h4:0<(y-1)^2+(x-1)*(y-1)+(x-1)^2-3*r^2 := by nlinarith only [h1,h2,h3]
 have h5:=mul_pos (sub_pos.mpr xy) h4
 unfold q; nlinarith only [h5]
theorem qLeft {r x y:ℝ} (hr:0≤r) (xy:x<y) (hy:y≤1-r) : q r x<q r y := by
 have h:=qRight (x:=2-y) (y:=2-x) hr (by linarith) (by linarith)
 unfold q at *;nlinarith only [h]
theorem exteriorRootsStrict {r:ℝ} (hr:0≤r) (p v:Pt r) (h:p.D<v.D) :
 p.a<v.a ∧ p.c<v.c := by
 obtain ⟨_,pa,pc,_⟩:=p.bounds hr
 obtain ⟨_,va,vc,_⟩:=v.bounds hr
 obtain ⟨qa,qc,_⟩:=p.identities
 obtain ⟨ra,rc,_⟩:=v.identities
 constructor
 · by_contra! hh;rcases hh.eq_or_lt with H|H
   · rw [H] at ra;linarith
   · have L:=qLeft hr H pa;linarith
 · by_contra! hh;rcases hh.eq_or_lt with H|H
   · rw [H] at rc;linarith
   · have L:=qRight hr vc H;linarith
theorem highA {r:ℝ} (p:Pt r) (ha:0<p.a) (hr:1/4≤r) : A r p.c≤S r p.a := by
 obtain ⟨_,_,hA,hS,_⟩:=p.identities;rw [hA,hS]
 by_contra! H
 have ha1:p.a<1 := by have k:=p.bounds (by linarith);linarith [k.2.1]
 have hb:p.a≤p.b:=p.ab
 have hb0:0<p.b := ha.trans_le hb
 have cs:p.c<2*p.a := by
   by_contra! hn
   have e:=(mul_le_mul_of_nonneg_left hn hb0.le)
   have hbc:=p.bc
   by_cases v:p.b<2*p.a
   · nlinarith only [H,e,mul_nonneg ha.le (sub_nonneg.mpr v.le)]
   · have v':2*p.a≤p.b:=le_of_not_gt v
     have k:=mul_le_mul_of_nonneg_left hbc hb0.le
     have g:=mul_nonneg (sub_nonneg.mpr v') (sub_nonneg.mpr hb)
     nlinarith only [H,k,g]
 have wt:2*r^2≤(p.c-1)*(1-p.a) := by
   have sum:=p.sum;have moment:=p.snd
   have hpoly:(p.b-p.a)*(p.c-p.b)=3*((p.c-1)*(1-p.a)-2*r^2) := by grind only
   nlinarith only [hpoly,mul_nonneg (sub_nonneg.mpr p.ab) (sub_nonneg.mpr p.bc)]
 have lt: (p.c-1)*(1-p.a)<(2*p.a-1)*(1-p.a) := mul_lt_mul_of_pos_right (by linarith) (by linarith)
 nlinarith only [wt,lt,sq_nonneg (p.a-3/4),mul_nonneg (sub_nonneg.mpr hr) (show 0≤r+1/4 by linarith)]
end Nielsen.PhaseOrder
