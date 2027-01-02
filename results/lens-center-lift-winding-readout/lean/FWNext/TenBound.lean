import FWNext.Multi
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Complex
namespace FW.Multi
variable {S O:Type*} [Fintype S] [Fintype O]
abbrev Ten := Fin 5 × Bool
def trScore (T:Test Ten S O) (x:S→ℂ) (f:S→ℕ) (i:Ten) :=
 outcome (T.e i) (branch x f (w10 i) false)
def duScore (T:Test Ten S O) (x:S→ℂ) (f:S→ℕ) (i:Ten) :=
 outcome (T.e i) (branch x f (w10 i) true)
def tenScore (T:Test Ten S O) (x:S→ℂ) (f:S→ℕ) :=
 (∑ i:Ten,mprob (T.e i) x f (w10 i))/10
theorem scoreSplit (T:Test Ten S O) (x:S→ℂ) (f:S→ℕ) :
  tenScore T x f=(3*(∑i:Ten,trScore T x f i)+2*(∑i:Ten,duScore T x f i))/50 := by
  simp only [tenScore,prob_branches,trScore,duScore,←Finset.sum_div,Finset.sum_add_distrib,←Finset.mul_sum]
  ring
theorem du_pair_cap (T:Test Ten S O) (x:S→ℂ) (f:S→ℕ) (hx:energy x=1) (g:Fin 5) :
   duScore T x f (g,false)+duScore T x f (g,true)≤1 := by
  classical
  let v:=branch x f (w10 (g,true)) true
  have eqv : branch x f (w10 (g,false)) true=v := by simp [v,branch,doublet_pair]
  have hh:=Finset.sum_le_sum_of_subset_of_nonneg (s:={(g,false),(g,true)}) (t:=Finset.univ)
     (Finset.subset_univ _) (fun k _ _=>show 0≤outcome (T.e k) v from energy_nn _)
  have hN:energy v=1:=by rw [show v=branch x f (w10 (g,true)) true from rfl,branch_norm,hx]
  simpa [duScore,eqv,v] using hh.trans ((T.total v).trans_eq hN)
theorem tr_cap (T:Test Ten S O) (x:S→ℂ) (f:S→ℕ) (hx:energy x=1) (i:Ten) : trScore T x f i≤1 :=
 (read_bounds _ _ (by rwa [branch_norm])).2
theorem both_caps (T:Test Ten S O) (x:S→ℂ) (f:S→ℕ) (hx:energy x=1) :
    (∑i:Ten,trScore T x f i)≤10 ∧ (∑i:Ten,duScore T x f i)≤5 := by
  constructor
  · calc _ ≤ ∑ _i:Ten,(1:ℝ) := Finset.sum_le_sum (fun i _=>tr_cap _ _ _ hx i)
         _ = _ := by norm_num [Fintype.card_prod]
  · rw [Fintype.sum_prod_type]
    calc _ ≤ ∑ _i:Fin 5,(1:ℝ) := by
            apply Finset.sum_le_sum; intro i _; simpa [add_comm] using du_pair_cap T x f hx i
         _ = _ := by norm_num
theorem upper_four_fifths (T:Test Ten S O) (x:S→ℂ) (f:S→ℕ) (hx:energy x=1) : tenScore T x f≤4/5 := by
  obtain ⟨ht,hd⟩:=both_caps T x f hx; rw [scoreSplit]; linarith
theorem ten_saturation (T:Test Ten S O) (x:S→ℂ) (f:S→ℕ) (hx:energy x=1) (he:tenScore T x f=4/5) (i:Ten) :
    trScore T x f i=1 := by
  obtain ⟨ht,hd⟩:=both_caps T x f hx; rw [scoreSplit] at he
  have hsum : (∑i:Ten,trScore T x f i)=10 := by linarith
  have diff : (∑i:Ten,(1-trScore T x f i))=0 := by rw [Finset.sum_sub_distrib,hsum]; norm_num [Fintype.card_prod]
  have h0:= (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>sub_nonneg.mpr (tr_cap T x f hx j))).mp diff i (Finset.mem_univ _)
  linarith
end FW.Multi
