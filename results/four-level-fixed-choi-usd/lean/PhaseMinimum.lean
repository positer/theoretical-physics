import PhaseSpectrum
namespace Nielsen.PhaseSpectrum
open Matrix Finset Nielsen.Cyclic Nielsen.CyclicOperational Nielsen.Discriminate
open scoped Matrix ComplexOrder
set_option maxHeartbeats 600000
/-- Sorting does not enter the diagonalization; it is used only to compare the six eigenvalues. -/
theorem highRows (x y c:ℝ) (hx:0≤x) (xy:x≤y) (yc:y≤c) :
 x*y≤(2*y^2+x*c)/3 ∧ x*y≤(2*c^2+x*y)/3 ∧ x*y≤y*c ∧ x*y≤x*c ∧
 x*y*c≤tplus x y c ∧ x*y*c≤tcyc x y c ∧ x*y*c≤tcyc x c y := by
 let d := y-x
 let e := c-y
 have hd:0≤d := sub_nonneg.mpr xy
 have he:0≤e := sub_nonneg.mpr yc
 have hy:y=x+d := by dsimp[d];ring
 have hc:c=x+d+e := by dsimp[d,e];ring
 rw [hy,hc]; unfold tplus tcyc
 refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
 all_goals
   apply sub_nonneg.mp
   ring_nf
   positivity
theorem minRows (x y c:ℝ) (hs:x+y+c=3) (hx:0≤x) (xy:x≤y) (yc:y≤c) :
 minimum (edge x y c) false=min (x*y) ((2*x^2+y*c)/3) ∧
 minimum (edge x y c) true=x*y*c := by
 obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := highRows x y c hx xy yc
 obtain ⟨i,hi,hl⟩:=minimum_attained (edge x y c) false
 obtain ⟨j,hj,hr⟩:=minimum_attained (edge x y c) true
 have v2:=rows x y c hs false
 have v3:=rows x y c hs true
 let P:=min (x*y) ((2*x^2+y*c)/3)
 have pA:P≤x*y := min_le_left _ _
 have pS:P≤(2*x^2+y*c)/3 := min_le_right _ _
 constructor
 · apply le_antisymm
   · apply le_min
     · simpa [v2,pairRow,Matrix.cons_val] using hl 5
     · simpa [v2,pairRow,Matrix.cons_val] using hl 0
   · rw [←hi,v2]; fin_cases i <;> simp [pairRow,Matrix.cons_val] <;>
       first | exact pA | exact pS | exact pA.trans h1 | exact pA.trans h2 | exact pA.trans h3 | exact pA.trans h4 | exact Or.inl h1 | exact Or.inl h2 | exact Or.inl h3 | exact Or.inl h4 | assumption
 · apply le_antisymm
   · simpa [v3,tripleRow,Matrix.cons_val] using hr 3
   · rw [←hj,v3];fin_cases j <;> simp [tripleRow,Matrix.cons_val] <;> assumption
variable {α:Type*} [Fintype α] [DecidableEq α]
/-- Actual arbitrary joint-POVM achievements and upper bounds, not a scalar cost oracle. -/
theorem canonicalTests (T:Matrix α L ℂ) (x y c:ℝ) (hs:x+y+c=3) (hx:0≤x) (xy:x≤y) (yc:y≤c)
 (hg:Tᴴ*T=Matrix.of (g (edge x y c) (star (edge x y c)))) (hi:IsUnit (Tᴴ*T).det) :
 Nielsen.LoopPaper.Tests T (min (x*y) ((2*x^2+y*c)/3)) (x*y*c) := by
 obtain ⟨h1,h2⟩:=minRows x y c hs hx xy yc
 have h:=products T (edge x y c) hg hi
 simpa only [Nielsen.LoopPaper.Tests,h1,h2] using h
end Nielsen.PhaseSpectrum
