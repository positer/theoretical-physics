import SwitchClass
noncomputable section
namespace SwitchLC
open QuadLC PhaseLC
def res (n : Bool) (a b d : ℝ) (j : ℕ) := enc (code n) 1 j-pol a b d j
def scale (n : Bool) : ℝ := if n then 4/3 else 8/9
theorem cheb (n : Bool) :
    IsLeast {r | ∃ a b d : ℝ, Good (res n a b d) r} (scale n) := by
  constructor
  · refine ⟨qa n,qb n,qd n,?_⟩
    have h : Good (silent n 1) (scale n) := silent_good n _ (by cases n <;> norm_num [scale]) _ (by cases n <;> norm_num [scale,amp])
    intro j hj; simpa [silent,res] using h j hj
  · rintro r ⟨a,b,d,g⟩
    have ⟨_,w,z⟩ := weights g
    cases n
    · have H : 3*delta (res false a b d) 0+delta (res false a b d) 1=16 := by norm_num [res,delta,enc,code,pol]; ring
      rw [H] at z; norm_num [scale] at *; linarith
    · have H : delta (res true a b d) 0+3*delta (res true a b d) 1=24 := by norm_num [res,delta,enc,code,pol]; ring
      rw [H] at w; norm_num [scale] at *; linarith

theorem full_choice (p : ℕ→ℤ) (hp : binary p) (h1 : p 1=1) (full : Full p) :
    ∃ n : Bool, ∀ j≤4, ∀ x : ℝ, enc p x j=enc (code n) x j := by
  obtain ⟨h3,h4⟩ := (classify p hp h1).1 full
  rcases hp 2 with h2|h2
  · refine ⟨true,?_⟩; intro j hj x
    interval_cases j <;> norm_num [enc,code,h1,h2,h3,h4]
  · refine ⟨false,?_⟩; intro j hj x
    interval_cases j <;> norm_num [enc,code,h1,h2,h3,h4]
end SwitchLC
