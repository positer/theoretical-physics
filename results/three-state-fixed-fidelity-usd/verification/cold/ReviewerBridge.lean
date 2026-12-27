import PhaseEndpoints
namespace ColdReview
open Nielsen.PhaseOrder Nielsen.PhaseSpectrum Nielsen.PhaseMain Nielsen.Cyclic Nielsen.Triangle Matrix
open scoped Matrix ComplexOrder
/-- Independent integration probe. The determinant is that of the original, not the sorted, parent. -/
theorem genuinePhysicalInterval {r d : ℝ} (hr : 0 < r) (h1 : r < 1) :
 (∃ (n : ℕ) (T : Matrix (Fin n) L ℂ), Input T r ∧ (Tᴴ*T).det = (d:ℂ)) ↔
  0 < d ∧ lo r < d ∧ d < hi r := by
 constructor
 · rintro ⟨n,T,h,hd⟩
   obtain ⟨u,z,a,b,c,hu,hz,hg,_,_,ha,hab,hbc,hfac,_⟩ :=
     allParents T h.normed (h.midEdge.trans h.leftEdge.symm) (h.rightEdge.trans h.leftEdge.symm) h.independent
   have ng := congrArg norm hz
   rw [norm_pow,norm_mul,norm_mul,h.leftEdge,h.midEdge,h.rightEdge] at ng
   have rn : ‖z‖=r := (pow_left_inj₀ (norm_nonneg _) hr.le (by decide : (3:ℕ)≠0)).mp (by simpa [pow_succ] using ng)
   have detinv : ((rephase T u)ᴴ*rephase T u).det=(Tᴴ*T).det := by simpa using gaugeChar T u hu 0
   have f0 : ((rephase T u)ᴴ*rephase T u).det=(a:ℂ)*b*c := by simpa using hfac 0
   rw [detinv,hd] at f0
   have real0 : d=a*b*c := by exact_mod_cast f0
   have posd : 0<d := real0 ▸ mul_pos (mul_pos ha (ha.trans_le hab)) (ha.trans_le (hab.trans hbc))
   have form := determinantLoop z
   rw [←hg,detinv,hd,←Complex.sq_norm,rn] at form
   have formula := Complex.ofReal_injective form
   have zi : (z^3).im≠0 := by rw [hz];exact h.genuine
   have zz : (z^3).re^2 + (z^3).im^2 = (r^3)^2 := by
     rw [←rn,←norm_pow,Complex.sq_norm,Complex.normSq_apply];ring
   have zs : (z^3).re^2 < (r^3)^2 := by nlinarith only [zz,sq_pos_of_ne_zero zi]
   have za : |(z^3).re| < r^3 := (sq_lt_sq₀ (abs_nonneg _) (pow_nonneg hr.le _)).mp (by simpa using zs)
   obtain ⟨ll,uu⟩ := abs_lt.mp za
   refine ⟨posd,?_,?_⟩
   · unfold lo; nlinarith only [formula,ll]
   · unfold hi; nlinarith only [formula,uu]
 · rintro ⟨pd,ld,du⟩
   obtain ⟨p,pa,eq⟩ := (domain hr h1).2 ⟨ld.le,du.le,pd⟩
   obtain ⟨x,y⟩ := simple hr p (by rwa [eq]) (by rwa [eq])
   obtain ⟨hT,_⟩ := inputParent hr.le p pa x y
   obtain ⟨G,_,_⟩ := realize p pa
   refine ⟨3,parent p.a p.b p.c,hT,?_⟩
   rw [G,←eq]
   simpa [Pt.D] using charDet p.a p.b p.c p.sum 0

/-- Directly on the unrestricted optimal physical tests, not just on the surrogate Pt. -/
theorem strictlyBetterOnEveryParent {α : Type*} [Fintype α] [DecidableEq α]
 (T : Matrix α L ℂ) {r x y : ℝ} (hr : 0<r)
 (hn : ∀ i,(Tᴴ*T) i i=1) (h01 : ‖(Tᴴ*T) 0 1‖=r) (h12 : ‖(Tᴴ*T) 1 2‖=r)
 (h20 : ‖(Tᴴ*T) 2 0‖=r) (hG : IsUnit (Tᴴ*T).det) (v : Nielsen.LoopPaper.Tests T x y) : x<y := by
 obtain ⟨_,z,a,b,c,_,hz,_,ts,sec,ha,ab,bc,_,w⟩ := allParents T hn (h12.trans h01.symm) (h20.trans h01.symm) hG
 have k := congrArg norm hz
 rw [norm_pow,norm_mul,norm_mul,h01,h12,h20] at k
 have e : ‖z‖=r := (pow_left_inj₀ (norm_nonneg _) hr.le (by decide : (3:ℕ)≠0)).mp (by simpa [pow_succ] using k)
 rw [←Complex.sq_norm,e] at sec
 let p : Pt r := ⟨a,b,c,ab,bc,ts,sec⟩
 obtain ⟨h2,h3⟩ := uniqueTests T w v
 rw [←h2,←h3]
 exact strictlyMore hr p ha
#print axioms genuinePhysicalInterval
#print axioms strictlyBetterOnEveryParent
end ColdReview
