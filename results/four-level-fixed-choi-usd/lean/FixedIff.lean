import Integrate
import Nec
namespace Nielsen.Integrate
open Matrix Nielsen.Witness Nielsen.Cyclic Nielsen.PhaseMain
open scoped Matrix
noncomputable section
/-- Genuine normalized fixed-Choi triples, arbitrary Gram gauge. The original input
predicate includes nonreal loop, independent parents, and equal edge magnitudes. -/
def AnyFixedDevice (r p q:ℝ):Prop := ∃A B C:Gate4,
 Aᴴ*A=1 ∧ Bᴴ*B=1 ∧ Cᴴ*C=1 ∧
 Input (colM A B C) r ∧ Nielsen.LoopPaper.Tests (colM A B C) p q

theorem anyOfOperational {r p q:ℝ}(hr:0≤r)(d:OperationalDevice r p q):AnyFixedDevice r p q:=by
 obtain ⟨A,B,C,z,hA,hB,hC,hg,rad,im,hi,t⟩:=d
 have zn:‖z‖=r:=(sq_eq_sq₀ (norm_nonneg z) hr).mp (by simpa only [Complex.sq_norm] using rad)
 refine ⟨A,B,C,hA,hB,hC,⟨?_,?_,?_,?_,hi,?_⟩,t⟩
 · intro i;rw [hg];fin_cases i <;> rfl
 · rw [hg];exact zn
 · rw [hg];exact zn
 · rw [hg];exact zn
 · rw [hg];change (z*z*z).im≠0;simpa only [pow_succ,pow_zero,one_mul] using im

theorem no_high_reversal {r p q p' q':ℝ}(hr:0≤r)(d:AnyFixedDevice r p q)
 (e:AnyFixedDevice r p' q')(o:p'<p)(s:q<q'):0<r ∧ r<1/2:=by
 obtain ⟨A,B,C,_,_,_,u,t⟩:=d
 obtain ⟨A',B',C',_,_,_,u',t'⟩:=e
 obtain ⟨X,hx,px,qx⟩:=spectrum _ u t
 obtain ⟨Y,hy,py,qy⟩:=spectrum _ u' t'
 have dxy:X.D<Y.D:=by simpa only [qx,qy] using s
 have cc: X.c<Y.c:=(Nielsen.PhaseOrder.exteriorRootsStrict hr X Y dxy).2
 constructor
 · by_contra! h
   linarith [(X.bounds hr).2.2.1,(Y.bounds hr).2.2.2]
 · by_contra! hi
   have uf (V:Nielsen.PhaseOrder.Pt r)(hp:0<V.a):V.P₂=Nielsen.PhaseOrder.A r V.c:=by
     obtain ⟨_,_,h1,h2,_⟩:=V.identities
     change min _ _ = _
     rw [←h1,←h2,min_eq_left (Nielsen.PhaseOrder.highA V hp (by linarith))]
   have xx:0<(Y.c-X.c)*(Y.c+X.c-3):=mul_pos (sub_pos.mpr cc) (by linarith [(X.bounds hr).2.2.1])
   have atwo:Nielsen.PhaseOrder.A r X.c<Nielsen.PhaseOrder.A r Y.c:=by unfold Nielsen.PhaseOrder.A;nlinarith only [xx]
   rw [←uf X hx,←uf Y hy,px,py] at atwo
   linarith

theorem fixedFourOperationalReversal_iff {r:ℝ}(hr:0≤r):
 (∃p q p' q':ℝ,AnyFixedDevice r p q ∧ AnyFixedDevice r p' q' ∧ p'<p ∧ q<q') ↔ 0<r ∧ r<1/2:=by
 constructor
 · rintro ⟨_,_,_,_,d,e,s,t⟩;exact no_high_reversal hr d e s t
 · rintro ⟨h,h'⟩
   obtain ⟨p,q,p',q',d,e,s,t⟩:=actualFixedFourReversal h h'
   exact ⟨p,q,p',q',anyOfOperational hr d,anyOfOperational hr e,s,t⟩
#print axioms anyOfOperational
#print axioms no_high_reversal
#print axioms fixedFourOperationalReversal_iff
end
end Nielsen.Integrate
