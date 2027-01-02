import SparseFour
noncomputable section
namespace Sparse
open CalShear PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC RawSection
/-- One shared intrinsic band angle and separate receiver quadratics; no mixing of independent drifts. -/
def angR (Y : Full) (j : Fin 5) := (unit (Y j e2 plus refc)).arg
theorem joint_read (L : Locks) (u : ℕ→ℤ) (g T v η : ℝ) (p : ℤ) (dc : Bool) (Y : Full) (y : ℝ)
 (hT : 0<T) (he : 0≤η) (hlt : η<v) (hw : World L u g T v η p dc Y y) :
 ∃ (a b d A B C : ℝ) (s : Fin 5→ℝ), (∀j,L true true j→s j=0) ∧
 ∀ j : Fin 5, ∃ (e f:ℝ) (t q:ℤ), |e|≤Real.arcsin (η/v) ∧ |f|≤Real.arcsin (η/v) ∧
 angY Y j = pol a b d j + enc u y j + s j + e + t*(2*Real.pi) ∧
 angR Y j = pol A B C j + s j + f + q*(2*Real.pi) := by
 classical
 obtain ⟨h,c,hc,D,gain,hy,src,locks,_,noise⟩:=hw
 have all (j:Fin 5) : ∃ (w θ : ℝ), 1≤w ∧ sval c true true j=(w:ℂ)*cis θ ∧ (L true true j→θ=0) := by
   by_cases hi:L true true j
   · obtain ⟨w,hw,eq⟩:=locks true true j hi
     exact ⟨w,0,hw,by simpa [cis] using eq,fun _=>rfl⟩
   · obtain ⟨w,θ,hw,_,eq⟩:=src true true j
     exact ⟨w,θ,hw,eq,fun h=>(hi h).elim⟩
 choose w s wh js hs using all
 let O:=fun k o θ=>originPhase o θ e2 1 k
 let b0:=fun k=>O k D.v D.ω - T*(g-g*h.2)
 have both (k:Control) (j:Fin 5) :
    ∃ (e:ℝ) (i:ℤ),|e|≤Real.arcsin (η/v) ∧
    (unit (Y j e2 plus k)).arg = pol (O k D.o D.α) (b0 k) (O k D.acc D.β) j -
       enc u (2*T*(p:ℝ)*H (blockDevice c hc g T h) e2 1 k) j + s j + e+i*(2*Real.pi) := by
    let z:=pol (O k D.o D.α) (b0 k) (O k D.acc D.β) j-
       enc u (2*T*(p:ℝ)*H (blockDevice c hc g T h) e2 1 k) j+s j
    have truth : actualS u (blockDevice c hc g T h) D T p j e2 1 k = ((v*w j:ℝ):ℂ)*cis z := by
      rw [actualS,QuadLC.physical_factor (blockDevice c hc g T h) D T (sign j*u j*p) j e2 1 k (by change (0:ℕ)<3; decide)
       (narrowB (fun _=>0) g T h 1 (Or.inr (Or.inr rfl))),genpos _ _ _ _ _ _ hT,js,gain,origin_polynomial]
      rw [show (1/40:ℂ)*cis (-(j:ℝ)*T*(g-g*h.2))*((w j:ℂ)*cis (s j))*(40*v:ℝ) =
          ((v*w j:ℝ):ℂ)*(cis (-(j:ℝ)*T*(g-g*h.2))*cis (s j)) by push_cast; ring,
          mul_assoc,←cis_add,←cis_add]
      congr 2
      unfold z b0 O pol enc
      rcases (show sign j=1 ∨ sign j= -1 by unfold sign; split <;> simp) with hj|hj <;>
       rw [hj] <;> push_cast <;> ring
    have hn:=noise j e2 plus k
    change ‖Y j e2 plus k - actualS u (blockDevice c hc g T h) D T p j e2 1 k‖≤η at hn
    rw [truth] at hn
    obtain ⟨e,eB,eq⟩:=unit_observed v η z (v*w j) _ (by nlinarith only [mul_nonneg (sub_nonneg.mpr (wh j)) (he.trans hlt.le)]) he hlt hn
    obtain ⟨i,hi⟩:=principal_lift (z+e)
    refine ⟨e,i,eB,?_⟩
    rw [eq]; change pr (z+e)=z+e+i*(2*Real.pi); linarith only [hi]
 refine ⟨O e1 D.o D.α,b0 e1,O e1 D.acc D.β,O (0,0) D.o D.α,b0 (0,0),O (0,0) D.acc D.β,s,hs,?_⟩
 intro j
 obtain ⟨e,t,eB,ae⟩:=both c1 j
 obtain ⟨f,q,fB,rf⟩:=both refc j
 refine ⟨e,f,t,q,eB,fB,?_,?_⟩
 · have row : H (blockDevice c hc g T h) e2 1 e1 = -(g*h.1) := by
      change H (dev g h) e2 1 e1 = _; rw [hrow]; simp [e1,e2,parallel]
   change angY Y j = pol _ _ _ j - enc u (2*T*(p:ℝ)*H (blockDevice c hc g T h) e2 1 e1) j + s j + e + t*(2*Real.pi) at ae
   rw [ae,row,hy]; simp only [c1]; unfold enc; ring
 · have row : H (blockDevice c hc g T h) e2 1 (0,0)=0 := by simp [H,dotDisp]
   change angR Y j = pol _ _ _ j - enc u (2*T*(p:ℝ)*H (blockDevice c hc g T h) e2 1 (0,0)) j + s j + f + q*(2*Real.pi) at rf
   simpa only [refc,row,mul_zero,enc,sub_zero] using rf
#print axioms joint_read
end Sparse
