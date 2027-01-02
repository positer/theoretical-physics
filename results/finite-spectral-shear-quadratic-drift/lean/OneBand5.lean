import PairUnique5
import Instrument5
noncomputable section
open scoped BigOperators
open RetainedLC CalShear PhaseLC
namespace S5
def exactOK (A:Mask) (z:ℂ) (C:I→ℂ):Prop := (∀k,‖C k‖≤1) ∧
 ∃r:I→ℝ, (∀j,active A j=1→1≤r j) ∧ ∀j,synth C j=obs A z r j
theorem exact_one (A:Mask) (z:ℂ) (hz:‖z‖=1) :
 IsLeast {v:ℝ|∃C,exactOK A z C ∧ v=fee C} (‖z-1‖*Km (count A)) := by
 let W:=inv (obs A z (fun _=>1))
 have hw : ∀j,synth W j=obs A z (fun _=>1) j:=synthInv _
 have eqw:=priceOf A W z (fun _=>1) hw;rw [priceUnit,valueKm] at eqw
 constructor
 · refine ⟨W,⟨feasible A z hz,fun _=>1,by simp,hw⟩,?_⟩;unfold fee;linarith
 · rintro v ⟨C,⟨_,r,hr,he⟩,rfl⟩
   have lo:=minimum A z hz r hr;rw [priceOf _ _ _ _ he,valueKm] at lo;unfold fee;linarith
theorem weak_one (A:Mask) (z:ℂ) (hz:‖z‖=1) (h₂:count A≠2) :
 IsLeast {v:ℝ|∃C,rayOK A z C ∧ v=fee C} (‖z-1‖*Km (count A)) := by
 let W:=inv (obs A z (fun _=>1))
 have hw : inRay A z W (fun _=>1) := by intro j;rw [phase_unit_obs];exact synthInv _ _
 have eqw:=ray_eq A z W (fun _=>1) hw
 rw [phaseUnit,priceUnit,valueKm] at eqw
 constructor
 · refine ⟨W,⟨feasible A z hz,fun _=>1,by simp,hw⟩,?_⟩;linarith
 · rintro v ⟨C,⟨_,r,hr,he⟩,rfl⟩
   have lo:=phaseLow A z hz r hr h₂;rw [ray_eq A z C r he,valueKm] at lo;linarith
theorem zero_one (A:Mask) :
 IsLeast {v:ℝ|∃C,rayOK A 1 C ∧ v=fee C} 0 := by
 refine ⟨⟨reg,⟨fun k=>registered_unit (false,false,k),fun _=>1,by simp,?_⟩,?_⟩,?_⟩
 · intro j; rw [regSynth,phase_unit_obs]; simp [obs,step]
 · simp [fee]
 · rintro d ⟨C,G,rfl⟩;exact Finset.sum_nonneg (fun _ _=>norm_nonneg _)
abbrev Band := Bool×Bool
def insertBand (b:Band) (C:I→ℂ) (q:Blocks) := if (q.1,q.2.1)=b then C q.2.2 else registered q
theorem insert_psd (b:Band) (C:I→ℂ) (hC:∀k,‖C k‖≤1) : ∀q,‖insertBand b C q‖≤1 := by
 intro q;unfold insertBand;split
 · exact hC _
 · exact registered_unit _
theorem insert_cost (b:Band) (C:I→ℂ):trDistance (insertBand b C)=fee C/40 := by
 rcases b with ⟨b,l⟩;rw [trCoef,cost_exp];unfold fee
 cases b <;> cases l <;> simp [Fintype.sum_bool,insertBand,registered]
theorem insert_min (b:Band) (P:(I→ℂ)→Prop) (K:ℝ) (hK:IsLeast {v:ℝ|∃C,P C∧v=fee C} K) :
 IsLeast {v:ℝ|∃C,P C∧v=trDistance (insertBand b C)} (K/40) := by
 obtain ⟨⟨C,hC,he⟩,lower⟩:=hK
 constructor
 · exact ⟨C,hC,by rw [he,insert_cost]⟩
 · rintro v ⟨C,hC,rfl⟩;rw [insert_cost];exact div_le_div_of_nonneg_right (lower ⟨C,hC,rfl⟩) (by norm_num)
theorem midpoint (A:Mask) (hc:count A=2) :
 active A (aff A 1)=1 ∧ active A (aff A 4)=1 ∧ active A (aff A 0)=0 ∧
 aff A 1+aff A 4=2*(aff A 0) := by
 have hq : ∀B:Mask, aff B 1+aff B 4=2*(aff B 0) := by decide +kernel
 norm_num [(affOK A).2.2.2 hc,hq]
end S5
