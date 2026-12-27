import PhaseDomain
namespace Nielsen.PhaseOrder
noncomputable def left (r:ℝ) (hr:0≤r):Pt r := ⟨1-2*r,1+r,1+r,by linarith,le_refl _,by ring,by ring⟩
noncomputable def right (r:ℝ) (hr:0≤r):Pt r := ⟨1-r,1-r,1+2*r,le_refl _,by linarith,by ring,by ring⟩
noncomputable def diff {r:ℝ} (p:Pt r):=S r p.a-A r p.c
theorem extremes {r:ℝ} (hr:0≤r) : (left r hr).D=lo r ∧ (right r hr).D=hi r ∧
 diff (left r hr)=r*(5*r-1) ∧ diff (right r hr)=r*(1-r) := by
 unfold left right Pt.D diff lo hi S A; refine ⟨?_,?_,?_,?_⟩ <;> ring
theorem encloses {r:ℝ} (hr:0≤r) (p:Pt r):lo r≤p.D ∧ p.D≤hi r := by
 have b:=p.bounds hr;obtain ⟨_,cl,_,cu⟩:=qEndpoints r
 rw [←p.identities.2.1,←cl,←cu]
 exact ⟨qRightLE hr (le_refl _) b.2.2.1,qRightLE hr b.2.2.1 b.2.2.2⟩
theorem antiA {r x y:ℝ} (xy:x<y) (hy:y≤3/2) : A r y<A r x := by
 have k:=mul_pos (sub_pos.mpr xy) (show 0<3-x-y by linarith); unfold A;nlinarith only [k]
theorem incA {r x y:ℝ} (xy:x<y) (hx:3/2≤x) : A r x<A r y := by
 have k:=mul_pos (sub_pos.mpr xy) (show 0<x+y-3 by linarith); unfold A;nlinarith only [k]
theorem lowOrders {r:ℝ} (hr:0≤r) (hu:r≤1/4) {p v:Pt r} (h:p.D<v.D) :
 S r p.a<S r v.a ∧ A r v.c<A r p.c ∧ diff p<diff v := by
 obtain ⟨aa,cc⟩:=exteriorRootsStrict hr p v h
 have pa:= (p.bounds hr).1;have vc:=(v.bounds hr).2.2.2
 have k:=mul_pos (sub_pos.mpr aa) (show 0<v.a+p.a-1 by linarith)
 have I:S r p.a<S r v.a:=by unfold S;nlinarith only [k]
 have J:=antiA (r:=r) cc (by linarith)
 exact ⟨I,J,by unfold diff;linarith⟩
theorem pmin {r:ℝ} (p:Pt r):p.P₂=min (A r p.c) (S r p.a) := by
 obtain ⟨_,_,a,s,_⟩:=p.identities;rw [a,s];rfl
theorem largeSector {r:ℝ} (h:1/5≤r) (p:Pt r) (hp:0<p.a):p.P₂=A r p.c := by
 rw [pmin];apply min_eq_left
 by_cases isHigh:1/4≤r
 · exact highA p hp isHigh
 · have hr:0≤r:=by linarith
   let l:=left r hr
   have d:l.D=lo r:=(extremes hr).1
   have s:0≤diff l := by change 0≤diff (left r hr);rw [(extremes hr).2.2.1];exact mul_nonneg hr (by linarith)
   have le:l.D≤p.D:=d ▸ (encloses hr p).1
   rcases le.eq_or_lt with eq|lt
   · have ex:l=p:=extOfD hr eq;rw [ex] at s;exact sub_nonneg.mp s
   · have k:=(lowOrders hr (le_of_not_ge isHigh) lt).2.2;exact sub_nonneg.mp (s.trans k.le)
noncomputable def diffAt (r c:ℝ):=S r (sa r c)-A r c
theorem diffAt_eq {r:ℝ} (p:Pt r):diffAt r p.c=diff p := by unfold diffAt diff;rw [sa_eq]
theorem peak {r:ℝ} (hr:0<r) (hu:r<1/5) :
 ∃! w:Pt r, diff w=0 := by
 let l:=left r hr.le;let u:=right r hr.le
 have el:diffAt r (1+r)=r*(5*r-1) := (diffAt_eq l).trans (extremes hr.le).2.2.1
 have eu:diffAt r (1+2*r)=r*(1-r) := (diffAt_eq u).trans (extremes hr.le).2.2.2
 have con:Continuous (diffAt r):=by unfold diffAt S sa A;fun_prop
 obtain ⟨cc,hc,hh⟩:=intermediate_value_Icc (a:=1+r) (b:=1+2*r) (by linarith) con.continuousOn
   (show (0:ℝ)∈Set.Icc _ _ by rw [el,eu];exact ⟨mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith),mul_nonneg hr.le (by linarith)⟩)
 obtain ⟨p,hp⟩:=existsAtC hr hc.1 hc.2
 have pe:diff p=0:=by rw [←diffAt_eq,hp,hh]
 refine ⟨p,pe,?_⟩;intro v hv
 rcases lt_trichotomy v.D p.D with H|H|H
 · have k:=(lowOrders hr.le (by linarith) H).2.2;linarith
 · exact extOfD hr.le H
 · have k:=(lowOrders hr.le (by linarith) H).2.2;linarith
theorem peakRegime {r:ℝ} (hr:0<r) (hu:r<1/5) :
 ∃ w:Pt r, lo r<w.D ∧ w.D<hi r ∧ diff w=0 ∧
 (∀ p:Pt r,p.D≤w.D→p.P₂=S r p.a) ∧ (∀ p:Pt r,w.D≤p.D→p.P₂=A r p.c) ∧
 (∀ p v:Pt r,p.D<v.D→v.D≤w.D→p.P₂<v.P₂) ∧ (∀ p v:Pt r,w.D≤p.D→p.D<v.D→v.P₂<p.P₂) := by
 obtain ⟨w,hw,_⟩:=peak hr hu
 have A1:=encloses hr.le w
 have L:lo r<w.D := by
   apply lt_of_le_of_ne A1.1;intro e
   have ex:(left r hr.le)=w:=extOfD hr.le ((extremes hr.le).1.trans e)
   have H:=(extremes hr.le).2.2.1;rw [ex,hw] at H
   have k:=mul_neg_of_pos_of_neg hr (show 5*r-1<0 by linarith);linarith
 have U:w.D<hi r := by
   apply lt_of_le_of_ne A1.2;intro e
   have ex:w=(right r hr.le):=extOfD hr.le (e.trans (extremes hr.le).2.1.symm)
   have H:=(extremes hr.le).2.2.2;rw [←ex,hw] at H
   have k:=mul_pos hr (show 0<1-r by linarith);linarith
 have B(p:Pt r)(h:p.D≤w.D):p.P₂=S r p.a := by
   rw [pmin,min_eq_right];change diff w=0 at hw
   rcases h.eq_or_lt with e|e
   · have ex:=extOfD hr.le e;rw [ex];unfold diff at hw;linarith
   · have k:=(lowOrders hr.le (by linarith) e).2.2;unfold diff at k hw;linarith
 have K (p:Pt r)(h:w.D≤p.D):p.P₂=A r p.c := by
   rw [pmin,min_eq_left]
   rcases h.eq_or_lt with e|e
   · have ex:=extOfD hr.le e;rw [←ex];unfold diff at hw;linarith
   · have k:=(lowOrders hr.le (by linarith) e).2.2;unfold diff at k hw;linarith
 refine ⟨w,L,U,hw,B,K,?_,?_⟩
 · intro p v h hv;rw [B p (h.le.trans hv), B v hv];exact (lowOrders hr.le (by linarith) h).1
 · intro p v hp h;rw [K p hp,K v (hp.trans h.le)];exact (lowOrders hr.le (by linarith) h).2.1
theorem middleRegime {r:ℝ} (hl:1/5≤r) (hu:r≤1/4) (p v:Pt r) (h:p.D<v.D):v.P₂<p.P₂ := by
 have hr:0≤r:=by linarith
 have a:0<p.a:=by linarith [(p.bounds hr).1]
 have b:0<v.a:=by linarith [(v.bounds hr).1]
 rw [largeSector hl v b,largeSector hl p a];exact (lowOrders hr hu h).2.1
theorem troughRegime {r:ℝ} (hl:1/4<r) (hu:r<1/2) :
 ∃ w:Pt r,w.c=3/2 ∧ lo r<w.D ∧ w.D<hi r ∧
 (∀ p v:Pt r,p.D<v.D→v.D≤w.D→v.P₂<p.P₂) ∧ (∀ p v:Pt r,w.D≤p.D→p.D<v.D→p.P₂<v.P₂) := by
 have hr:0<r:=by linarith
 obtain ⟨w,hw⟩:=existsAtC (c:=3/2) hr (by linarith) (by linarith)
 have L:lo r<w.D:=by rw [←(extremes hr.le).1,rightIff hr.le,hw];change 1+r<3/2;linarith
 have U:w.D<hi r:=by rw [←(extremes hr.le).2.1,rightIff hr.le,hw];change 3/2<1+2*r;linarith
 have sec(p:Pt r):p.P₂=A r p.c:=largeSector (by linarith) p (by linarith [(p.bounds hr.le).1])
 refine ⟨w,hw,L,U,?_,?_⟩
 · intro p v hv hh
   have c:v.c≤w.c:=le_of_not_gt (fun h=>not_lt_of_ge hh ((rightIff hr.le w v).mpr h))
   rw [sec,sec];exact antiA ((rightIff hr.le p v).mp hv) (hw ▸ c)
 · intro p v hh hv
   have c:w.c≤p.c:=le_of_not_gt (fun h=>not_lt_of_ge hh ((rightIff hr.le p w).mpr h))
   rw [sec,sec];exact incA ((rightIff hr.le p v).mp hv) (hw ▸ c)
theorem highRegime {r:ℝ} (hl:1/2≤r) (p v:Pt r) (pa:0<p.a) (va:0<v.a) (h:p.D<v.D):p.P₂<v.P₂ := by
 have hr:0≤r:=by linarith
 rw [largeSector (by linarith) p pa,largeSector (by linarith) v va]
 exact incA ((rightIff hr p v).mp h) (by linarith [(p.bounds hr).2.2.1])
end Nielsen.PhaseOrder
