import PhasePhysical
namespace Nielsen.PhaseSpectrum
open Matrix Finset Nielsen.Cyclic Nielsen.CyclicOperational Nielsen.Discriminate Nielsen.ChoiDevice
open scoped Matrix ComplexOrder
inductive Perm3 (x y z:ℝ): ℝ→ℝ→ℝ→Prop
 | p0 : Perm3 x y z x y z
 | p1 : Perm3 x y z x z y
 | p2 : Perm3 x y z y x z
 | p3 : Perm3 x y z y z x
 | p4 : Perm3 x y z z x y
 | p5 : Perm3 x y z z y x
theorem sortable (x y z:ℝ) : ∃ a b c, a≤b ∧ b≤c ∧ Perm3 x y z a b c := by
 rcases le_total x y with h|h
 · rcases le_total y z with e|e
   · exact ⟨_,_,_,h,e,.p0⟩
   · rcases le_total x z with v|v
     · exact ⟨_,_,_,v,e,.p1⟩
     · exact ⟨_,_,_,v,h,.p4⟩
 · rcases le_total x z with e|e
   · exact ⟨_,_,_,h,e,.p2⟩
   · rcases le_total y z with v|v
     · exact ⟨_,_,_,v,e,.p3⟩
     · exact ⟨_,_,_,v,h,.p5⟩
theorem Perm3.rev {x y z a b c:ℝ} (h:Perm3 x y z a b c):Perm3 a b c x y z := by cases h <;> constructor
theorem Perm3.total {x y z a b c:ℝ} (h:Perm3 x y z a b c):a+b+c=x+y+z := by cases h <;> ring
noncomputable abbrev row (x y z:ℝ) (t:Bool) := if t then tripleRow x y z else pairRow x y z
theorem rowPerm {x y z a b c:ℝ} (h:Perm3 x y z a b c) (t:Bool) (i:E) :
 ∃ j:E, row x y z t i=row a b c t j := by
  cases h
  · refine ⟨(if t then (![0,1,2,3,4,5]:E→E) else ![0,1,2,3,4,5]) i,?_⟩
    cases t <;> fin_cases i <;> simp [row,tripleRow,pairRow,tplus,tcyc,Matrix.cons_val] <;> ring_nf <;> simp
  · refine ⟨(if t then (![0,2,1,3,5,4]:E→E) else ![0,2,1,3,5,4]) i,?_⟩
    cases t <;> fin_cases i <;> simp [row,tripleRow,pairRow,tplus,tcyc,Matrix.cons_val] <;> ring_nf <;> simp
  · refine ⟨(if t then (![0,2,1,3,5,4]:E→E) else ![1,0,2,4,3,5]) i,?_⟩
    cases t <;> fin_cases i <;> simp [row,tripleRow,pairRow,tplus,tcyc,Matrix.cons_val] <;> ring_nf <;> simp
  · refine ⟨(if t then (![0,1,2,3,4,5]:E→E) else ![2,0,1,5,3,4]) i,?_⟩
    cases t <;> fin_cases i <;> simp [row,tripleRow,pairRow,tplus,tcyc,Matrix.cons_val] <;> ring_nf <;> simp
  · refine ⟨(if t then (![0,1,2,3,4,5]:E→E) else ![1,2,0,4,5,3]) i,?_⟩
    cases t <;> fin_cases i <;> simp [row,tripleRow,pairRow,tplus,tcyc,Matrix.cons_val] <;> ring_nf <;> simp
  · refine ⟨(if t then (![0,2,1,3,5,4]:E→E) else ![2,1,0,5,4,3]) i,?_⟩
    cases t <;> fin_cases i <;> simp [row,tripleRow,pairRow,tplus,tcyc,Matrix.cons_val] <;> ring_nf <;> simp
theorem minPerm {x y z a b c:ℝ} (h:Perm3 x y z a b c) (hs:x+y+z=3) (t:Bool) :
 minimum (edge x y z) t=minimum (edge a b c) t := by
 have hs':a+b+c=3 := h.total.trans hs
 obtain ⟨i,hi,li⟩:=minimum_attained (edge x y z) t
 obtain ⟨j,hj,lj⟩:=minimum_attained (edge a b c) t
 obtain ⟨k,hk⟩:=rowPerm h.rev t j
 obtain ⟨m,hm⟩:=rowPerm h t i
 have R:=rows x y z hs t
 have R':=rows a b c hs' t
 change (if t then tripleRow a b c else pairRow a b c) j = _ at hk
 change (if t then tripleRow x y z else pairRow x y z) i = _ at hm
 apply le_antisymm
 · rw [←hj,R',hk];exact (li k).trans_eq (R k)
 · rw [←hi,R,hm];exact (lj m).trans_eq (R' m)
end Nielsen.PhaseSpectrum
