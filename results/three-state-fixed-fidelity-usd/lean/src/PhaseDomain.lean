import PhaseOrder
import Mathlib.Topology.Order.IntermediateValue
namespace Nielsen.PhaseOrder
noncomputable def lo (r:ℝ):=(1-2*r)*(1+r)^2
noncomputable def hi (r:ℝ):=(1+2*r)*(1-r)^2
theorem qEndpoints (r:ℝ):q r (1-2*r)=lo r ∧ q r (1+r)=lo r ∧ q r (1-r)=hi r ∧ q r (1+2*r)=hi r := by
 unfold q lo hi;refine ⟨?_,?_,?_,?_⟩ <;> ring
theorem qLeftLE {r x y:ℝ} (hr:0≤r) (xy:x≤y) (h:y≤1-r) : q r x≤q r y := by
 rcases xy.eq_or_lt with H|H
 · rw [H]
 · exact (qLeft hr H h).le
theorem qRightLE {r x y:ℝ} (hr:0≤r) (h:1+r≤x) (xy:x≤y) : q r x≤q r y := by
 rcases xy.eq_or_lt with H|H
 · rw [H]
 · exact (qRight hr h H).le
theorem rightIff {r:ℝ} (hr:0≤r) (p v:Pt r) : p.D<v.D ↔ p.c<v.c := by
 constructor
 · exact fun h=>(exteriorRootsStrict hr _ _ h).2
 · intro h
   obtain ⟨_,cp,_⟩:=p.identities;obtain ⟨_,cv,_⟩:=v.identities
   rw [←cp,←cv];exact qRight hr (p.bounds hr).2.2.1 h
theorem extOfD {r:ℝ} (hr:0≤r) {p v:Pt r} (h:p.D=v.D) : p=v := by
 have cc:p.c=v.c := le_antisymm (le_of_not_gt (fun hh=> by have H:=(rightIff hr v p).mpr hh;linarith))
   (le_of_not_gt (fun hh=>by have H:=(rightIff hr p v).mpr hh;linarith))
 have qa:=p.identities.1;have ra:=v.identities.1
 have aa:p.a=v.a := by
   rcases lt_trichotomy p.a v.a with A|A|A
   · have H:=qLeft hr A (v.bounds hr).2.1;linarith
   · exact A
   · have H:=qLeft hr A (p.bounds hr).2.1;linarith
 have bb:p.b=v.b:=by linarith [p.sum,v.sum]
 cases p;cases v;simp_all
theorem existsAtD {r d:ℝ} (hr:0<r) (hl:lo r≤d) (hu:d≤hi r) : ∃ p:Pt r,p.D=d := by
 obtain ⟨e1,e2,e3,e4⟩:=qEndpoints r
 have con:Continuous (q r) := by unfold q;fun_prop
 obtain ⟨a,ha,qa⟩:=intermediate_value_Icc (a:=1-2*r) (b:=1-r) (by linarith) con.continuousOn
   (show d∈Set.Icc _ _ by rw [e1,e3];exact ⟨hl,hu⟩)
 obtain ⟨c,hc,qc⟩:=intermediate_value_Icc (a:=1+r) (b:=1+2*r) (by linarith) con.continuousOn
   (show d∈Set.Icc _ _ by rw [e2,e4];exact ⟨hl,hu⟩)
 let b:=3-a-c
 have ac:a<c:=by linarith [ha.2,hc.1]
 have e:(c-a)*(c^2+c*a+a^2-3*c-3*a+3*(1-r^2))=0 := by
   unfold q at qa qc;nlinarith only [qa,qc]
 have f:=(mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ac.ne')
 have sum:a+b+c=3:=by dsimp[b];ring
 have snd:a*b+b*c+c*a=3*(1-r^2) := by dsimp[b];nlinarith only [f]
 have L:(b-a)*(c-a)=3*((1-a)^2-r^2) := by dsimp[b];nlinarith only [f]
 have R:(c-a)*(c-b)=3*((c-1)^2-r^2) := by dsimp[b];nlinarith only [f]
 have la:r≤1-a:=by linarith [ha.2]
 have rc:r≤c-1:=by linarith [hc.1]
 have yl:=(sq_le_sq₀ hr.le (hr.le.trans la)).mpr la
 have yr:=(sq_le_sq₀ hr.le (hr.le.trans rc)).mpr rc
 have ab:a≤b := by by_contra! v; have k:=mul_neg_of_neg_of_pos (sub_neg.mpr v) (sub_pos.mpr ac);nlinarith only [k,L,yl]
 have bc:b≤c := by by_contra! v; have k:=mul_neg_of_pos_of_neg (sub_pos.mpr ac) (sub_neg.mpr v);nlinarith only [k,R,yr]
 let p:Pt r:=⟨a,b,c,ab,bc,sum,snd⟩
 exact ⟨p,p.identities.1.symm.trans qa⟩
theorem domain {r d:ℝ} (hr:0<r) (r1:r<1) :
 (∃ p:Pt r,0<p.a ∧ p.D=d) ↔ lo r≤d ∧ d≤hi r ∧ 0<d := by
 obtain ⟨e1,e2,e3,e4⟩:=qEndpoints r
 constructor
 · rintro ⟨p,ha,rfl⟩
   obtain ⟨la,au,cl,cu⟩:=p.bounds hr.le
   have lt:=qRightLE hr.le (le_refl (1+r)) cl;have gt:=qRightLE hr.le cl cu
   rw [e2,p.identities.2.1] at lt;rw [e4,p.identities.2.1] at gt
   exact ⟨lt,gt,mul_pos (mul_pos ha (ha.trans_le p.ab)) (ha.trans_le (p.ab.trans p.bc))⟩
 · rintro ⟨hl,hu,hd⟩
   obtain ⟨p,hp⟩:=existsAtD hr hl hu
   have b0:0<p.b:=by have z:=p.bounds hr.le;linarith [p.sum,p.ab,z.2.2.2]
   have c0:=b0.trans_le p.bc
   refine ⟨p,?_,hp⟩
   have h:p.a*(p.b*p.c)>0 := by rw [←mul_assoc];change 0<p.D;rwa [hp]
   exact pos_of_mul_pos_left h (mul_pos b0 c0).le
noncomputable def sa (r c:ℝ) := (3-c-Real.sqrt (12*r^2-3*(c-1)^2))/2
theorem sa_eq {r:ℝ} (p:Pt r):sa r p.c=p.a := by
 have h:=p.identities.2.2.2.2.2.2.1
 unfold sa;rw [←h,Real.sqrt_sq (sub_nonneg.mpr p.ab)];linarith [p.sum]
theorem existsAtC {r c:ℝ} (hr:0<r) (cl:1+r≤c) (cu:c≤1+2*r) :
 ∃ p:Pt r, p.c=c := by
 obtain ⟨e1,e2,e3,e4⟩:=qEndpoints r
 obtain ⟨p,hp⟩:=existsAtD (d:=q r c) hr (e2 ▸ qRightLE hr.le (le_refl _) cl) (e4 ▸ qRightLE hr.le cl cu)
 refine ⟨p,?_⟩
 have pe: q r p.c=q r c:=p.identities.2.1.trans hp
 rcases lt_trichotomy p.c c with H|H|H
 · have k:=qRight hr.le (p.bounds hr.le).2.2.1 H;linarith
 · exact H
 · have k:=qRight hr.le cl H;linarith
end Nielsen.PhaseOrder
