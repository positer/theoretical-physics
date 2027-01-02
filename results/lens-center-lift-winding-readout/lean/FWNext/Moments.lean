import FWNext.TenBound
import Mathlib.Algebra.Polynomial.Roots
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Complex Polynomial
namespace FW.Multi
variable {S O:Type*} [Fintype S] [Fintype O]
def weightsPoly (x:S→ℂ) (f:S→ℕ) : Polynomial ℂ := ∑s,monomial (f s) (normSq (x s):ℂ)
theorem evaluate_moments (x:S→ℂ) (f:S→ℕ) (n:ℕ) :
   (weightsPoly x f).eval (ζ^n)=moment x f n := by
  simp [weightsPoly,Polynomial.eval_finsetSum,moment,pow_mul]
theorem zero_count (x:S→ℂ) (f:S→ℕ) (hx:energy x=1) {m:ℕ} (hb:∀s,f s≤m)
    (Z:Finset (Fin 15)) (hz:∀j∈Z,moment x f j.val=0) : Z.card≤m := by
  classical
  let P:=weightsPoly x f
  have p1:(weightsPoly x f).eval (ζ^0)=1 := by
    rw [evaluate_moments]; simp only [moment,zero_mul,pow_zero,mul_one,←Complex.ofReal_sum]
    change (energy x:ℂ)=1; rw [hx]; norm_num
  have nn:P≠0 := by intro h; change weightsPoly x f=0 at h; simp [h] at p1
  let F:Fin 15 ↪ ℂ := ⟨fun i=>ζ^i.val,fun i j h=> Fin.ext (by simpa [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using (root_mod _ _).mp h)⟩
  calc Z.card=(Z.map F).card := (Finset.card_map ..).symm
       _ ≤ P.natDegree := by
         apply Polynomial.card_le_degree_of_subset_roots
         intro z h
         obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp (show z∈Z.map F from h)
         exact (Polynomial.mem_roots nn).mpr ((evaluate_moments x f j.val).trans (hz j hj))
       _ ≤ m := Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _=>(Polynomial.natDegree_monomial_le _).trans (hb i))
def fiveZero (j:Fin 15):Bool := j.val%5≠0
theorem five_differences (j:Fin 15) (hj:fiveZero j) :
   ∃ i l:Fin 5, ∃ b c:Bool, i≠l ∧ (j.val+xi (w5 i) b)%15=xi (w5 l) c := by revert j; decide
theorem proper_difference (i l:Fin 5) (b c:Bool) (h:i≠l) :
   ∃j:Fin 15,fiveZero j ∧ (j.val+xi (w5 i) b)%15=xi (w5 l) c := by revert i l b c; decide
theorem ten_differences (j:Fin 15) (hj:j≠0) :
   ∃ i l:Ten,i≠l ∧ (j.val+xi (w10 i) false)%15=xi (w10 l) false := by revert j; decide
theorem branch_inner (x:S→ℂ) (f:S→ℕ) (w v:ℕ) (b c:Bool) (j:Fin 15)
    (h:(j.val+xi w b)%15=xi v c) :
   ip (branch x f w b) (branch x f v c)=moment x f j.val :=
   phase_inner _ _ _ _ _ (by simpa [xi] using h)
theorem five_roots (T:Test (Fin 5) S O) (x:S→ℂ) (f:S→ℕ) (hx:energy x=1) (hp:∀ i,mprob (T.e i) x f (w5 i)=1) :
   ∀ j:Fin 15,fiveZero j →moment x f j.val=0 := by
  intro j hj; obtain ⟨i,l,b,c,ne,h⟩:=five_differences j hj
  rw [←branch_inner x f _ _ b c _ h]
  exact extremes_orthogonal (T.e i) _ _ (by rwa [branch_norm]) (by rwa [branch_norm])
    (certain T i x f _ hx (hp i) b) (cross_zero T ne _ (by rwa [branch_norm]) (certain T l x f _ hx (hp l) c))
theorem five_min_lower (T:Test (Fin 5) S O) (x:S→ℂ) (f:S→ℕ) (hx:energy x=1) {m:ℕ} (hb:∀s,f s≤m) (hp:∀i,mprob (T.e i) x f (w5 i)=1) : 12≤m := by
  let Z:=Finset.univ.filter (fun j:Fin 15=>fiveZero j)
  have card : Z.card=12 := by decide
  rw [←card]; exact zero_count x f hx hb Z (fun j hj=>five_roots T x f hx hp j (Finset.mem_filter.mp hj).2)
theorem ten_roots (T:Test Ten S O) (x:S→ℂ) (f:S→ℕ) (hx:energy x=1) (h:tenScore T x f=4/5) :
   ∀ j:Fin 15,j≠0→moment x f j.val=0 := by
  intro j hj; obtain ⟨i,l,ne,v⟩:=ten_differences j hj
  rw [←branch_inner x f _ _ false false _ v]
  exact extremes_orthogonal (T.e i) _ _ (by rwa [branch_norm]) (by rwa [branch_norm])
   (ten_saturation T x f hx h i) (cross_zero T ne _ (by rwa [branch_norm]) (ten_saturation T x f hx h l))
theorem ten_min_lower (T:Test Ten S O) (x:S→ℂ) (f:S→ℕ) (hx:energy x=1) {m:ℕ} (hb:∀s,f s≤m)
    (h:tenScore T x f=4/5) : 14≤m := by
  let Z:=Finset.univ.erase (0:Fin 15)
  have card : Z.card=14 := by decide
  rw [←card]; exact zero_count x f hx hb Z (fun j hj=>ten_roots T x f hx h j (Finset.mem_erase.mp hj).1)
end FW.Multi
