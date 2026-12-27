import PhaseBranches
namespace Nielsen.PhaseOrder
theorem simple {r:ℝ} (hr:0<r) (p:Pt r) (ld:lo r<p.D) (du:p.D<hi r):p.a<p.b ∧ p.b<p.c := by
 obtain ⟨_,_,_,_,i1,i2,_⟩:=p.identities
 have b:=p.bounds hr.le
 obtain ⟨L,_,R,_⟩:=qEndpoints r
 constructor
 · apply lt_of_le_of_ne p.ab;intro E
   have hs:(1-p.a)^2=r^2:=by rw [E] at i2 ⊢;nlinarith only [i2]
   have ha:1-p.a=r:=by apply (sq_eq_sq₀ (by linarith [b.2.1]) hr.le).mp;exact hs
   have a:p.a=1-r:=by linarith
   have h:=p.identities.1;rw [a,R] at h;linarith
 · apply lt_of_le_of_ne p.bc;intro E
   have hs:(p.c-1)^2=r^2:=by rw [E] at i1;nlinarith only [i1]
   have hc:p.c-1=r:=by apply (sq_eq_sq₀ (by linarith [b.2.2.1]) hr.le).mp;exact hs
   have c:p.c=1+r:=by linarith
   have h:=p.identities.2.1;rw [c,(qEndpoints r).2.1] at h;linarith
def Reversed (r:ℝ):Prop:=∃ p v:Pt r,0<p.a ∧ 0<v.a ∧ p.a<p.b ∧ p.b<p.c ∧
 v.a<v.b ∧ v.b<v.c ∧ p.D<v.D ∧ v.P₂<p.P₂
theorem pickDescending {r L U:ℝ} (hr:0<r) (r2:r<1/2) (l:lo r≤L) (u:U≤hi r) (lu:L<U)
 (f:∀ p v:Pt r,L≤p.D→p.D<v.D→v.D≤U→v.P₂<p.P₂):Reversed r := by
 let x:ℝ:=(2*L+U)/3;let y:ℝ:=(L+2*U)/3
 have lx:L<x:=by dsimp[x];linarith
 have xy:x<y:=by dsimp[x,y];linarith
 have yu:y<U:=by dsimp[y];linarith
 obtain ⟨p,hp⟩:=existsAtD hr (l.trans lx.le) ((xy.trans yu).le.trans u)
 obtain ⟨v,hv⟩:=existsAtD hr (l.trans (lx.trans xy).le) (yu.le.trans u)
 have lp:lo r<p.D:= hp ▸ (l.trans_lt lx)
 have uv:v.D<hi r:= hv ▸ (yu.trans_le u)
 have o:p.D<v.D:=by rwa [hp,hv]
 have ps:=simple hr p lp (o.trans uv);have vs:=simple hr v (lp.trans o) uv
 exact ⟨p,v,by linarith [(p.bounds hr.le).1],by linarith [(v.bounds hr.le).1],
 ps.1,ps.2,vs.1,vs.2,o,f p v (hp ▸ lx.le) o (hv ▸ yu.le)⟩
theorem reversalIff {r:ℝ} (nn:0≤r):Reversed r ↔ 0<r ∧ r<1/2 := by
 constructor
 · rintro ⟨p,v,pa,va,_,_,_,_,o,z⟩
   constructor
   · apply lt_of_le_of_ne nn;intro h;have bp:=p.bounds nn;have bv:=v.bounds nn
     have h':= (rightIff nn p v).mp o;linarith [bp.2.2.1,bv.2.2.2]
   · by_contra! high;have k:=highRegime high p v pa va o;linarith
 · rintro ⟨hr,hh⟩
   by_cases h1:r<1/5
   · obtain ⟨w,L,U,_,_,_,_,desc⟩:=peakRegime hr h1
     exact pickDescending hr hh L.le (le_refl _) U (fun p v a b _=>desc p v a b)
   · by_cases h2:r≤1/4
     · have lu:lo r<hi r:=by unfold lo hi;nlinarith only [mul_pos (sq_pos_of_pos hr) hr]
       exact pickDescending hr hh (le_refl _) (le_refl _) lu (fun p v _ h _=>middleRegime (le_of_not_gt h1) h2 p v h)
     · obtain ⟨w,_,L,U,desc,_⟩:=troughRegime (lt_of_not_ge h2) hh
       exact pickDescending hr hh (le_refl _) U.le L (fun p v _ h k=>desc p v h k)
end Nielsen.PhaseOrder
