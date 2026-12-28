import PhaseGeneral
import PhaseOrder
namespace Nielsen.PhaseMain
open Nielsen.PhaseOrder Nielsen.PhaseSpectrum Nielsen.Cyclic Nielsen.CyclicOperational Nielsen.Discriminate Matrix
open scoped Matrix ComplexOrder
set_option maxHeartbeats 800000
variable {α:Type*} [Fintype α] [DecidableEq α]
/-- Absolute equality of the reported optimal values follows from the actual POVM bound and attainment. -/
theorem uniqueTests (T:Matrix α L ℂ) {a b c d:ℝ} (h:Nielsen.LoopPaper.Tests T a b) (v:Nielsen.LoopPaper.Tests T c d) :
 a=c ∧ b=d := by
 obtain ⟨⟨ha,ua⟩,⟨hb,ub⟩⟩:=h;obtain ⟨⟨hc,uc⟩,⟨hd,ud⟩⟩:=v
 have a1:=ua _ hc;have a2:=uc _ ha;have b1:=ub _ hd;have b2:=ud _ hb
 simp [E] at a1 a2 b1 b2
 exact ⟨le_antisymm a2 a1,le_antisymm b2 b1⟩
structure Input (T:Matrix α L ℂ) (r:ℝ) : Prop where
 normed:∀ i,(Tᴴ*T) i i=1
 leftEdge:‖(Tᴴ*T) 0 1‖=r
 midEdge:‖(Tᴴ*T) 1 2‖=r
 rightEdge:‖(Tᴴ*T) 2 0‖=r
 independent:IsUnit (Tᴴ*T).det
 genuine:((Tᴴ*T) 0 1*(Tᴴ*T) 1 2*(Tᴴ*T) 2 0).im≠0
theorem spectrum (T:Matrix α L ℂ) {r a b:ℝ} (h:Input T r) (v:Nielsen.LoopPaper.Tests T a b) :
 ∃ p:Pt r,0<p.a ∧ p.P₂=a ∧ p.D=b := by
 obtain ⟨u,z,x,y,c,_,hz,_,ts,t2,ap,ab,bc,_,ht⟩:=allParents T h.normed (h.midEdge.trans h.leftEdge.symm)
   (h.rightEdge.trans h.leftEdge.symm) h.independent
 have kn:=congrArg norm hz
 rw [norm_pow,norm_mul,norm_mul,h.leftEdge,h.midEdge,h.rightEdge] at kn
 have rn:0≤r:=h.leftEdge ▸ norm_nonneg _
 have eq:‖z‖=r := (pow_left_inj₀ (norm_nonneg _) rn (by decide : (3:ℕ)≠0)).mp (by simpa [pow_succ] using kn)
 rw [←Complex.sq_norm,eq] at t2
 let p:Pt r:=⟨x,y,c,ab,bc,ts,t2⟩
 obtain ⟨e1,e2⟩:=uniqueTests T ht v
 exact ⟨p,ap,e1,e2⟩
end Nielsen.PhaseMain
