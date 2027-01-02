import FW.Blind
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
noncomputable section
open Complex
namespace FW.Multi
variable {S O I:Type*} [Fintype S] [Fintype O] [Fintype I]
/-- A family of common outcome Kraus maps with a possible inconclusive remainder. Full
measurements are included. The output index may include unobserved Kraus coordinates. -/
structure Test (I S O:Type*) [Fintype I] [Fintype S] [Fintype O] where
  e : I→Effect S O
  total : ∀ y,∑ i,outcome (e i) y ≤ energy y
def xi (w:ℕ) (b:Bool):ℕ := ((if b then 12 else 2)*w)%15
def branch (x:S→ℂ) (f:S→ℕ) (w:ℕ) (b:Bool) := phaseState x f (xi w b)
theorem phases (x:S→ℂ) (f:S→ℕ) (w:ℕ) :
    sector x f w 0=branch x f w false ∧ sector x f w 3=branch x f w true := by
  have H (n k:ℕ) : (ζ^n)^k=ζ^((n%15)*k) := by
    rw [pow_mul,←root_reduce]
  constructor <;> funext s
  · exact congrArg (fun c:ℂ=>c*x s) (H (2*w) (f s))
  · exact congrArg (fun c:ℂ=>c*x s) (H (12*w) (f s))
theorem prob_branches (E:Effect S O) (x:S→ℂ) (f:S→ℕ) (w:ℕ) :
  mprob E x f w=(3*outcome E (branch x f w false)+2*outcome E (branch x f w true))/5 := by
  obtain ⟨h,g⟩:=phases x f w
  simp [mprob,average,h,g]
theorem branch_norm (x:S→ℂ) (f:S→ℕ) (w:ℕ) (b:Bool) : energy (branch x f w b)=energy x := phase_norm .. 
theorem cross_zero (T:Test I S O) {i j:I} (hij:i≠j) (x:S→ℂ) (hx:energy x=1)
    (hj:outcome (T.e j) x=1) : outcome (T.e i) x=0 := by
  classical
  have hh:=Finset.sum_le_sum_of_subset_of_nonneg (s:={i,j}) (t:=Finset.univ)
    (Finset.subset_univ _) (fun k _ _=>show 0≤outcome (T.e k) x from energy_nn _)
  have h2:outcome (T.e i) x+outcome (T.e j) x≤energy x := by
    simpa [hij] using hh.trans (T.total x)
  have hn:0≤outcome (T.e i) x:=energy_nn _
  linarith
theorem certain (T:Test I S O) (i:I) (x:S→ℂ) (f:S→ℕ) (w:ℕ) (hx:energy x=1)
    (h:mprob (T.e i) x f w=1) (b:Bool) : outcome (T.e i) (branch x f w b)=1 := by
  rw [prob_branches] at h
  have H (c:Bool):outcome (T.e i) (branch x f w c)≤1 := (read_bounds _ _ (by rwa [branch_norm])).2
  cases b <;> linarith [H true,H false]
def w5 (i:Fin 5) := 2+3*i.val
def w10 (i:Fin 5 × Bool):ℕ := if i.2 then ![10,11,7,13,14] i.1 else ![5,1,2,8,4] i.1
theorem realized_candidates : (∀ i, w10 i<15 ∧ 5*w10 i%15≠0) ∧
 (∀ w:Fin 15,admissible w→ ∃! i,w10 i=w.val) ∧
 (∀ w:Fin 15,w.val%3=2 ↔ ∃! i,w5 i=w.val) := by unfold admissible; simp only [ExistsUnique]; decide
theorem doublet_pair (i:Fin 5) : xi (w10 (i,false)) true=xi (w10 (i,true)) true := by revert i; decide
end FW.Multi
