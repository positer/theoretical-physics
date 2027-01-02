import FW.Singlet
set_option autoImplicit false
noncomputable section
open Complex
namespace FW
variable {S O:Type*} [Fintype S] [Fintype O]
/-- A normalized neutral pair in the two-dimensional holonomy eigenspace: both color
    coordinates are included with their duals, rather than treating one colored basis state
    as directly observable without a compensator. -/
def doublet (x:S→ℂ) (f:S→ℕ) (w:ℕ) (i j:Fin 5):S→ℂ :=
  if (i = j) ∧ ((3 : ℕ) ≤ i.val) then (c:ℂ) • path x f w i else 0
theorem doublet_Born (E:Effect S O) (x:S→ℂ) (f:S→ℕ) (w:ℕ) :
    ∑ i:Fin 5, ∑ j:Fin 5,outcome E (doublet x f w i j)=outcome E (path x f w 3) := by
  have hz:outcome E 0=0 := by simp [outcome,energy]
  have hc : normSq (c:ℂ)=1/2 := by simp [normSq_apply,c_sq]
  have hh (i:Fin 5) : outcome E ((c:ℂ) • path x f w i)=(1/2)*outcome E (path x f w i) := by rw [outcome,map_smul,energy_scaled,hc];rfl
  have h4 : path x f w 4=path x f w 3 := rfl
  simp [Fin.sum_univ_succ,doublet,hz,-Complex.coe_smul];rw [h4, hh]; ring
theorem doublet_perfect_two :
    ∃ E:Effect (Fin 3) Unit,
    (∑ i:Fin 5,∑ j:Fin 5,outcome E (doublet triple Fin.val 5 i j))-
    (∑ i:Fin 5,∑ j:Fin 5,outcome E (doublet triple Fin.val 8 i j))=1 := by
  let v := path triple Fin.val 5 3
  have hv : energy v=1 := by rw [show v=path triple Fin.val 5 3 from rfl,path_energy,triple_norm]
  refine ⟨testVector v hv,?_⟩
  rw [doublet_Born,doublet_Born,test_prob,test_prob]; exact triple_perfect _
def neutralSuccess (m:ℕ):Prop := ∃ (n:ℕ) (x:Fin n→ℂ) (f:Fin n→ℕ) (outdim:ℕ)
    (E:Effect (Fin n) (Fin outdim)), energy x=1 ∧ (∀s,f s≤m) ∧ mprob E x f 5 -mprob E x f 8=1
def relabelScalar (E:Effect S Unit) : Effect S (Fin 1) where
  K := {toFun:=fun x _=>E.K x ()
        map_smul':=by intro; intros; ext; simp
        map_add':=by intro; intros; ext; simp}
  contract v := by simpa [energy,Fin.sum_univ_succ] using E.contract v
theorem sameScalar (E:Effect S Unit) (x:S→ℂ) (w:ℕ) (f:S→ℕ) :
    mprob (relabelScalar E) x f w=mprob E x f w := by
  simp [mprob,average,outcome,relabelScalar,energy]
theorem min_budget : IsLeast {m|neutralSuccess m} 9 := by
  constructor
  · obtain ⟨E,h⟩:=blind_witness_nine
    exact ⟨3,path9,wind9,1,relabelScalar E,path9_norm,wind9_support,by simpa [sameScalar] using h⟩
  · intro m hm; by_contra! low
    obtain ⟨n,x,f,o,E,hx,hf,h⟩:=hm
    exact no_blind_eight x f (fun s=>by have := hf s; omega) hx E h
end FW
