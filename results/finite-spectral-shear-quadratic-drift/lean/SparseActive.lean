import SparseGauge
noncomputable section
namespace Sparse
open CalShear PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC RawSection
def plus : Band := ⟨1,Or.inr (Or.inr rfl)⟩
def angY (Y : Full) (j : Fin 5) := (unit (Y j e2 plus c1)).arg
theorem genpos (c : Blocks→ℂ) (hc : ∀b,‖c b‖≤1) (g T : ℝ) (h : Disp) (j : Fin 5) (hT : 0<T) :
 bg (blockDevice c hc g T h) T j e2 1 =
 (1/40:ℂ)*cis (-(j:ℝ)*T*(g-g*h.2))*sval c true true j := by
 rw [general_spectrum _ _ _ _ _ _ j.isLt hT _ _ (Or.inr (Or.inr rfl))]
 norm_num [fullSpec,Fintype.sum_bool,spos,filter,negc,CalShear.sgn,dsplit,dotDisp,ax1,ax2,e2]
 <;> congr 3 <;> ring

theorem lock_phase (L : Locks) (u : ℕ→ℤ) (g T v η : ℝ) (p : ℤ) (dc : Bool) (Y : Full) (y : ℝ)
 (hT : 0<T) (he : 0≤η) (hlt : η<v) (hw : World L u g T v η p dc Y y) :
 ∃ a b d : ℝ, ∀ (j : Fin 5), L true true j →
  ∃ (E : ℝ) (t : ℤ), |E|≤Real.arcsin (η/v) ∧
  angY Y j = pol a b d j + enc u y j + E + t*(2*Real.pi) := by
 obtain ⟨h,c,hc,D,gain,hy,_,locks,_,noise⟩:=hw
 let O := fun o θ=>originPhase o θ e2 1 e1
 refine ⟨O D.o D.α, O D.v D.ω - T*(g-g*h.2), O D.acc D.β,?_⟩
 intro j hj
 obtain ⟨A,hA,js⟩:=locks true true j hj
 let q := pol (O D.o D.α) (O D.v D.ω - T*(g-g*h.2)) (O D.acc D.β) j + enc u y j
 have row : H (blockDevice c hc g T h) e2 1 e1 = -(g*h.1) := by
   change H (dev g h) e2 1 e1 = _
   rw [hrow]; simp [e1,e2,parallel]
 have exactf : actualS u (blockDevice c hc g T h) D T p j e2 1 e1 = ((v*A:ℝ):ℂ)*cis q := by
   rw [actualS,QuadLC.physical_factor (blockDevice c hc g T h) D T (sign j*u j*p) j e2 1 e1 (by change (0:ℕ)<3; decide)
       (narrowB (fun _=>0) g T h 1 (Or.inr (Or.inr rfl))),genpos _ _ _ _ _ _ hT,js,gain,origin_polynomial,row]
   rw [show (1/40:ℂ)*cis (-(j:ℝ)*T*(g-g*h.2))*(A:ℂ)*(40*v:ℝ) =
      ((v*A:ℝ):ℂ)*cis (-(j:ℝ)*T*(g-g*h.2)) by push_cast; ring, mul_assoc,←cis_add]
   congr 2
   unfold q O pol enc
   rw [hy]
   rcases (show sign j=1 ∨ sign j= -1 by unfold sign; split <;> simp) with hj|hj <;>
    rw [hj] <;> push_cast <;> ring
 have hn:=noise j e2 plus c1
 change ‖Y j e2 plus c1-actualS u (blockDevice c hc g T h) D T p j e2 1 e1‖≤η at hn
 rw [exactf] at hn
 obtain ⟨E,hE,eq⟩:=unit_observed v η q (v*A) _ (by nlinarith only [mul_nonneg (sub_nonneg.mpr hA) (he.trans hlt.le)]) he hlt hn
 obtain ⟨t,ht⟩:=principal_lift (q+E)
 refine ⟨E,t,hE,?_⟩
 change (unit (Y j e2 plus c1)).arg=q+E+t*(2*Real.pi)
 rw [eq]; change pr (q+E)=_; linarith only [ht]
#print axioms lock_phase
end Sparse
