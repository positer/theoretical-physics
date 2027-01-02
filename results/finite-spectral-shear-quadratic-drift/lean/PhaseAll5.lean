import Trace5
import PhaseLower5
noncomputable section
open scoped BigOperators
open CalShear PhaseLC
namespace S5
def phaseObs (A:Mask) (z:ℂ) (r:I→ℝ) (j:I) := 1+phaseStep A z r j
theorem semantics (A:Mask) (z:ℂ) (r:I→ℝ) (j:I) :
 phaseObs A z r j = if active A j=1 then (r j:ℂ)*z else (r j:ℂ) := by
 rcases activeCases A j with e|e <;> simp [phaseObs,phaseStep,step,e]
theorem phase_unit_obs (A:Mask) (z:ℂ) : phaseObs A z (fun _=>1)=obs A z (fun _=>1) := by
 funext j; simp only [phaseObs,obs,phaseUnit]
def phaseOK (A:Mask) (z:Bool→ℂ) (C:Blocks→ℂ) : Prop :=
 (∀q,‖C q‖≤1) ∧ ∀(x l:Bool), ∃ r:I→ℝ, (∀j,1≤r j) ∧ ∀j:I, sval C x l j=phaseObs A (z l) r j
theorem phaseWitness (A:Mask) (z:Bool→ℂ) (hz:∀l,‖z l‖=1) : phaseOK A z (witness A z) := by
 refine ⟨(witness_ok A z hz).1,?_⟩; intro x l; refine ⟨fun _=>1,by simp,?_⟩; intro j
 rw [phase_unit_obs, svalSynth]; simpa only [witness] using synthInv (obs A (z l) (fun _=>1)) j
theorem cost_exp (C:Blocks→ℂ) : coefDistance C=(∑ x : Bool, ∑l : Bool,∑ k:I,‖C (x,l,k)-reg k‖)/40 := by
 simp [coefDistance,Fintype.sum_prod_type,registered,Blocks]
theorem cost_spect (A:Mask) (C:I→ℂ) :
 price A (fun j=>synth C j-1)=5*(∑k,‖C k-reg k‖) := by
 rw [priceInv]; congr 1
 have h : (fun j=>synth C j-1)=(fun j=>synth C j-synth reg j) := by simp [regSynth]
 rw [h]; simp only [invSub,invSynth]
theorem weak_min (A:Mask) (z:Bool→ℂ) (hz:∀l,‖z l‖=1) (h₂:count A≠2) :
 IsLeast {d:ℝ|∃C,phaseOK A z C ∧ d=trDistance C} (answer A z) := by
 have ew (x l:Bool) : ‖z l-1‖*T A=5*∑ k,‖witness A z (x,l,k)-reg k‖ := by
  rw [←priceUnit A, priceOf A (fun k=>witness A z (x,l,k)) (z l) (fun _=>1)
    (fun j=>by simpa only [witness] using synthInv (obs A (z l) (fun _=>1)) j)]
 have lo (C:Blocks→ℂ) (G:phaseOK A z C) (x l:Bool) : ‖z l-1‖*T A≤5*∑k,‖C (x,l,k)-reg k‖ := by
  obtain ⟨r,hr,hy⟩:=G.2 x l
  simp_rw [svalSynth] at hy
  have he:(fun j=>synth (fun k=>C (x,l,k)) j-1)=phaseStep A (z l) r := by
   funext j; rw [hy]; unfold phaseObs; ring
  rw [←cost_spect A,he]; exact phaseLow A _ (hz _) _ hr h₂
 constructor
 · refine ⟨witness A z, phaseWitness A z hz,?_⟩; rw [trCoef,cost_exp]; unfold answer
   simp only [Fintype.sum_bool]; linarith [ew false false,ew false true,ew true false,ew true true]
 · rintro d ⟨C,G,rfl⟩; rw [trCoef,cost_exp]; unfold answer
   simp only [Fintype.sum_bool]; linarith [lo C G false false,lo C G true true,lo C G false true,lo C G true false]
theorem weak_signed (A:Mask) (h₂:count A≠2) (t:ℝ) :
 IsLeast {d:ℝ|∃C,phaseOK A (signs t) C ∧ d=trDistance C} (4/40*‖cis t-1‖*Km (count A)) := by
 rw [←signedAnswer]; exact weak_min _ _ (fun _=>cis_norm _) h₂
end S5
