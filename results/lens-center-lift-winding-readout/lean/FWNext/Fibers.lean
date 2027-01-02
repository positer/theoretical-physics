import FWNext.Projectors
import FWNext.Fourier
import FWNext.Mixed
set_option autoImplicit false
noncomputable section
namespace FW.Multi
variable {S O:Type*} [Fintype S] [Fintype O]
def lifts (other:Bool) (i:Fin 5):ℕ := if other then 1+3*i.val else w5 i
theorem identifies_lifts (c:Bool) (w:Fin 15) :
 (w.val%3=(if c then 1 else 2)) ↔ ∃!i,lifts c i=w.val := by revert c w; simp only [ExistsUnique]; decide
theorem diff_all (c:Bool) (j:Fin 15) (hj:fiveZero j) :
 ∃ i l:Fin 5,∃a b:Bool,i≠l ∧ (j.val+xi (lifts c i) a)%15=xi (lifts c l) b := by revert c j; decide
theorem diff_only (c:Bool) (i l:Fin 5) (h:i≠l) (a b:Bool):
 ∃j:Fin 15,fiveZero j ∧ (j.val+xi (lifts c i) a)%15=xi (lifts c l) b := by revert c i l a b; decide
theorem lifts_roots (T:Test (Fin 5) S O) (x:S→ℂ) (f:S→ℕ) (c:Bool) (hx:energy x=1)
 (h:∀i,mprob (T.e i) x f (lifts c i)=1) : ∀j:Fin 15,fiveZero j→moment x f j.val=0 := by
 intro j hj; obtain ⟨i,l,a,b,ne,eq⟩:=diff_all c j hj
 rw [←branch_inner x f _ _ a b _ eq]
 exact extremes_orthogonal (T.e i) _ _ (by rwa [branch_norm]) (by rwa [branch_norm])
  (certain T i x f _ hx (h i) a) (cross_zero T ne _ (by rwa [branch_norm]) (certain T l x f _ hx (h l) b))
theorem lifts_iff (x:S→ℂ) (f:S→ℕ) (c:Bool) (hx:energy x=1) :
 (∃T:Test (Fin 5) S S,∀i,mprob (T.e i) x f (lifts c i)=1) ↔ ∀j:Fin 15,fiveZero j→moment x f j.val=0 := by
 constructor
 · rintro ⟨T,h⟩;exact lifts_roots T x f c hx h
 · intro h
   obtain ⟨T,hT⟩:=cell_test (fun i b=>branch x f (lifts c i) b) (by
     intro i l ne a b; obtain ⟨j,hj,e⟩:=diff_only c i l ne a b
     exact (branch_inner x f _ _ a b j e).trans (h j hj))
   refine ⟨T,fun i=>?_⟩
   rw [prob_branches,hT,hT,branch_norm,branch_norm,hx];norm_num
theorem lifts_lower (T:Test (Fin 5) S O) (x:S→ℂ) (f:S→ℕ) (c:Bool) (hx:energy x=1)
 {m:ℕ} (hf:∀s,f s≤m) (h:∀i,mprob (T.e i) x f (lifts c i)=1) : 12≤m := by
 let Z:=Finset.univ.filter (fun j:Fin 15=>fiveZero j)
 have card:Z.card=12:=by decide
 rw [←card]; exact zero_count x f hx hf Z (fun j hj=>lifts_roots T x f c hx h j (Finset.mem_filter.mp hj).2)
theorem lifts_witness (c:Bool) : ∃T:Test (Fin 5) (Fin 5) (Fin 5),∀i,mprob (T.e i) (flat 5) (fun a=>3*a.val) (lifts c i)=1 := by
 apply (lifts_iff _ _ _ (flat_norm (by decide))).mpr; intro j hj
 apply flat_zero
 · exact (show ∀k:Fin 15,fiveZero k→¬15∣k.val*3 by decide) j hj
 · exact ⟨j.val,by omega⟩
theorem mixed_both_fibers {A:Type*} [Fintype A] (P:Ensemble A S) (T:Test (Fin 5) S O) (f:S→ℕ)
 (c:Bool) {m:ℕ} (hf:∀s,f s≤m) (h:∀i,avg P (fun a=>mprob (T.e i) (P.x a) f (lifts c i))=1) : 12≤m := by
 obtain ⟨a,ha⟩:=has_component P
 apply lifts_lower T (P.x a) f c (P.unit a) hf
 intro i; apply mean_sat P _ _ (h i) a ha
 intro b; rw [prob_branches]
 have HC (d:Bool):outcome (T.e i) (branch (P.x b) f (lifts c i) d)≤1 :=
  (read_bounds _ _ (by rw [branch_norm,P.unit])).2
 linarith [HC true,HC false]
end FW.Multi
