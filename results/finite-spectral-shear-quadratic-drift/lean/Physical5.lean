import DFT5
import CalGeneralSpec
noncomputable section
open scoped BigOperators
open RetainedLC CalShear PhaseLC RawSection
namespace S5
theorem svalSynth (C:Blocks→ℂ) (x w:Bool) (j:I) :
 sval C x w j=synth (fun k=>C (x,w,k)) j := by
 unfold sval synth
 apply Finset.sum_congr rfl; intro k _
 rw [show -(k*j)=(-j)*k by rw [neg_mul,mul_comm],Emul,Eneg]; simp [E,zpow_neg]
def obs (A:Mask) (z:ℂ) (r:I→ℝ) (j:I) := 1+step A z r j
theorem priceOf (A:Mask) (C:I→ℂ) (z:ℂ) (r:I→ℝ)
 (h : ∀j,synth C j=obs A z r j) :
 price A (step A z r) = 5* ∑ k,‖C k-reg k‖ := by
 rw [priceInv]; congr 1
 apply Finset.sum_congr rfl; intro k _; congr 1
 have hh : step A z r=fun j=>synth C j-synth reg j := by funext j; rw [h,regSynth]; unfold obs; ring
 rw [hh,invSub,invSynth,invSynth]
theorem feasible (A:Mask) (z:ℂ) (hz:‖z‖=1) : ∀k, ‖inv (obs A z (fun _=>1)) k‖≤1 := by
 intro k; unfold inv; rw [norm_div]; norm_num
 have h (j:I) : ‖obs A z (fun _=>1) j‖=1 := by
  rcases activeCases A j with e|e <;> simp [obs,step,e,hz]
 have hb := norm_sum_le Finset.univ (fun j=>obs A z (fun _=>1) j*E (k*j))
 simp only [norm_mul,h,Eunit,one_mul] at hb
 simpa [div_le_iff₀] using hb
end S5
namespace S5
open CalShear PhaseLC
def registered (q : Blocks) : ℂ := reg q.2.2
def coefDistance (C : Blocks→ℂ) := (∑ q, ‖C q-registered q‖)/40
def gridOK (A:Mask) (z:Bool→ℂ) (C : Blocks→ℂ) : Prop :=
 (∀q,‖C q‖≤1) ∧ ∀(x l:Bool), ∃r:I→ℝ,(∀j,active A j=1→1≤r j) ∧
 ∀j:I,CalShear.sval C x l j=obs A (z l) r j
def witness (A:Mask) (z:Bool→ℂ) (q:Blocks) :=
 inv (obs A (z q.2.1) (fun _=>1)) q.2.2
theorem witness_ok (A:Mask) (z:Bool→ℂ) (hz:∀ l,‖z l‖=1) : gridOK A z (witness A z) := by
 refine ⟨fun q=>feasible A _ (hz _) _,?_⟩
 intro x l; refine ⟨fun _=>1,by simp,?_⟩; intro j
 rw [svalSynth]; simpa only [witness] using synthInv (obs A (z l) (fun _=>1)) j
def answer (A:Mask) (z:Bool→ℂ) :=
 (2*(‖z false-1‖+‖z true-1‖)*T A)/(40*5)
theorem min_coef (A:Mask) (z:Bool→ℂ) (hz:∀ l,‖z l‖=1) :
 IsLeast {d:ℝ|∃ C,gridOK A z C ∧ d=coefDistance C} (answer A z) := by
 have expand (C:Blocks→ℂ) : coefDistance C =
  (∑ x : Bool,∑ l : Bool,∑ k:I,‖C (x,l,k)-reg k‖)/40 := by
  simp [coefDistance,Fintype.sum_prod_type,registered,Blocks]
 have aux (C:Blocks→ℂ) (G:gridOK A z C) (x l:Bool) :
   ‖z l -1‖ * T A ≤ 5*(∑ k,‖C (x,l,k)-reg k‖) := by
  obtain ⟨r,hr,e⟩:=G.2 x l
  simp_rw [svalSynth] at e
  rw [←priceOf _ _ _ _ e]; exact minimum _ _ (hz l) _ hr
 have eqW (x l:Bool) :
   ‖z l -1‖ * T A = 5*(∑ k,‖witness A z (x,l,k)-reg k‖) := by
  rw [←priceUnit A, priceOf A (fun k=>witness A z (x,l,k)) (z l) (fun _=>1) (fun j=>by simpa only [witness] using synthInv (obs A (z l) (fun _=>1)) j)]
 constructor
 · refine ⟨witness A z,witness_ok A z hz,?_⟩
   rw [expand]; unfold answer
   simp only [Fintype.sum_bool]; linarith [eqW false false,eqW false true,eqW true false,eqW true true]
 · rintro d ⟨C,G,rfl⟩
   rw [expand]; unfold answer
   simp only [Fintype.sum_bool]; linarith [aux C G false false,aux C G true false,aux C G false true,aux C G true true]
end S5
