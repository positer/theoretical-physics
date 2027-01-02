import SparseActive
import Cal40Risk
import CalRegWorld
import SparseWeights
noncomputable section
namespace Sparse
open CalShear PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC RawSection
theorem fine_lift (L : Locks) (n : Bool) (on : ∀ j∈mask n,L true true j)
 (g T v η : ℝ) (p : ℤ) (dc : Bool) (Y : Full) (y : ℝ)
 (hT : 0<T) (he : 0≤η) (hlt : η<v) (hw : World L (code n) g T v η p dc Y y) :
 ∃ (τ : ℝ) (t : ℤ), |τ|≤18*Real.arcsin (η/v) ∧
 phaseSum n (angY Y)=freqW n*y+τ+(t:ℝ)*(2*Real.pi) := by
 obtain ⟨a,b,d,h⟩:=lock_phase L (code n) g T v η p dc Y y hT he hlt hw
 exact weighted_lift n _ a b d y _ (fun j hj=>h j (on j hj))
theorem registered_in (L : Locks) (u : ℕ→ℤ) (g T v η : ℝ) (p : ℤ) (dc : Bool) (Y : Full) (y : ℝ)
 (H : Reg40 u g T v η p dc Y y) : World L u g T v η p dc Y y := by
 obtain ⟨h,c,hc,D,gain,hy,eq,dc,n⟩:=H
 refine ⟨h,c,hc,D,gain,hy,?_,?_,dc,n⟩
 · rw [eq,←cfun_registered (fun _=>0) (by simp)]; exact cfun_pi _
 · intro x w j _
   refine ⟨1,le_rfl,?_⟩
   rw [eq,←cfun_registered (fun _=>0) (by simp),cfun_sval]; simp [cis]
theorem four_exact (L : Locks) (n : Bool) (on : ∀ j∈mask n,L true true j)
 (g T v η : ℝ) (p : ℤ) (dc : Bool) (r : ℝ)
 (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v)
 (small : Real.arcsin (η/v)<Real.pi/60) :
 Ach L (code n) g T v η p dc r ↔ amp n (Real.arcsin (η/v))≤r := by
 let α := Real.arcsin (η/v)
 have ha : 0≤α := Real.arcsin_nonneg.mpr (div_nonneg he (he.trans hlt.le))
 have hmax : α≤Real.pi := by linarith [Real.arcsin_le_pi_div_two (η/v),Real.pi_pos]
 have hsafe : (if n then 30 else 18)*(2*α)<Real.pi := by change α<Real.pi/60 at small; cases n <;> norm_num <;> linarith
 have hsafe' : (if n then 30 else 18)*α<Real.pi := by change α<Real.pi/60 at small; cases n <;> norm_num <;> linarith
 have rad : radius v η Real.pi=2*α := by change α+min α Real.pi=2*α; rw [min_eq_left hmax]; ring
 constructor
 · rintro ⟨F,f⟩
   have H : CanReg40 (code n) g T v η p dc r := ⟨F,fun Y y h=>f Y y (registered_in _ _ _ _ _ _ _ _ _ _ h)⟩
   have hh := (registered_exact_iff _ _ _ _ _ _ _ _ hg hT hp he hlt).1 H
   exact (exact_small n α r ha hsafe').1 ((same_codes ..).1 hh)
 · intro hr
   have hc:CanAuthor40 (code n) g T v η Real.pi p dc (amp n (2*α)) := by
     apply (actual_small_risk n dc g T v η Real.pi p _ hg hT hp he hlt Real.pi_pos.le (rad.symm ▸ hsafe)).2
     rw [rad]
   obtain ⟨F,hF⟩:=hc
   refine ⟨fun Y=>F Y-pr (freqW n*F Y-phaseSum n (angY Y))/freqW n,?_⟩
   intro Y y hw
   have hA:Author40 (code n) g T v η Real.pi p dc Y y := by
     obtain ⟨h,c,hc',D,gain,hy,sok,_,dc',n'⟩:=hw
     exact ⟨h,c,hc',D,gain,hy,sok,dc',n'⟩
   obtain ⟨τ,t,ht,hW⟩:=fine_lift L n on g T v η p dc Y y hT he hlt hw
   obtain ⟨k,hk⟩:=fine_refine n (F Y) y _ τ α t ht hW (hF Y y hA) small
   exact ⟨k,hk.trans hr⟩
#print axioms fine_lift
#print axioms fine_refine
#print axioms four_exact
end Sparse
