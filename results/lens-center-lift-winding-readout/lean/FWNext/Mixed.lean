import FWNext.Moments
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace FW.Multi
variable {S O A:Type*} [Fintype S] [Fintype O] [Fintype A]
/-- Finite convex decomposition of the joint path plus optional reference state, chosen
independently of the Wilson parameter. Scores of a single common test extend affinely. -/
structure Ensemble (A S:Type*) [Fintype A] [Fintype S] where
  wt:A→ℝ
  nn:∀a,0≤wt a
  mass:∑a,wt a=1
  x:A→S→ℂ
  unit:∀a,energy (x a)=1
def avg (P:Ensemble A S) (g:A→ℝ) := ∑a,P.wt a*g a
theorem mean_le (P:Ensemble A S) (g:A→ℝ) {c:ℝ} (hg:∀a,g a≤c) : avg P g≤c := by
 calc _ ≤ ∑a,P.wt a*c := Finset.sum_le_sum fun a _=>mul_le_mul_of_nonneg_left (hg a) (P.nn a)
      _ = c := by rw [←Finset.sum_mul,P.mass,one_mul]
theorem mean_sat (P:Ensemble A S) (g:A→ℝ) {c:ℝ} (hg:∀a,g a≤c) (h:avg P g=c)
     (a:A) (ha:0<P.wt a):g a=c := by
  have z:(∑a,P.wt a*(c-g a))=0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,P.mass,one_mul]
    change c-avg P g=0; rw [h,sub_self]
  have hh: P.wt a*(c-g a)=0 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _=>mul_nonneg (P.nn b) (sub_nonneg.mpr (hg b)))).mp z a (Finset.mem_univ _)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left ha.ne')).symm
theorem has_component (P:Ensemble A S):∃a,0<P.wt a := by
  by_contra! h
  have z:∀a,P.wt a=0:=fun a=>le_antisymm (h a) (P.nn a)
  have H:=P.mass; simp [z] at H
theorem mix_five_min (P:Ensemble A S) (T:Test (Fin 5) S O) (f:S→ℕ) {m:ℕ} (hf:∀s,f s≤m)
 (h:∀i,avg P (fun a=>mprob (T.e i) (P.x a) f (w5 i))=1) : 12≤m := by
  obtain ⟨a,ha⟩:=has_component P
  apply five_min_lower T (P.x a) f (P.unit a) hf
  intro i
  apply mean_sat P _ _ (h i) a ha
  intro b; rw [prob_branches]
  have HC (c:Bool):outcome (T.e i) (branch (P.x b) f (w5 i) c)≤1 :=
    (read_bounds _ _ (by rw [branch_norm,P.unit])).2
  linarith [HC true,HC false]
theorem mix_ten_upper (P:Ensemble A S) (T:Test Ten S O) (f:S→ℕ):
 avg P (fun a=>tenScore T (P.x a) f)≤4/5 := mean_le P _ (fun a=>upper_four_fifths T _ _ (P.unit a))
theorem mix_ten_min (P:Ensemble A S) (T:Test Ten S O) (f:S→ℕ) {m:ℕ} (hf:∀s,f s≤m)
 (h:avg P (fun a=>tenScore T (P.x a) f)=4/5):14≤m := by
  obtain ⟨a,ha⟩:=has_component P
  exact ten_min_lower T _ f (P.unit a) hf (mean_sat P _ (fun b=>upper_four_fifths T _ _ (P.unit b)) h a ha)
/-- The amplitude index can in particular be path × reference; the winding map then
ignores the reference coordinate. The universal bounds above apply without factorization. -/
def ignoreReference {K R:Type*} (w:K→ℕ) (s:K×R) := w s.1
end FW.Multi
