import CyclicOperational
namespace Nielsen.Reversal
open Matrix Finset Nielsen.Cyclic Nielsen.CyclicOperational
noncomputable def branch (negative : Bool) (r:ℝ) : ℂ := if negative then (1+root)*(r:ℂ) else (r:ℂ)
def listval (neg t:Bool) (r:ℝ) : E→ℝ :=
 match neg,t with
 | false,false => ![1+2*r+3*r^2,1-r,1-r,(1-r)^2,(1-r)*(1+2*r),(1-r)*(1+2*r)]
 | false,true => ![1+3*r^2+2*r^3,1-r^3,1-r^3,1-3*r^2+2*r^3,1-r^3,1-r^3]
 | true,false => ![1+r,1+r,1-2*r+3*r^2,(1+r)*(1-2*r),(1+r)*(1-2*r),(1+r)^2]
 | true,true => ![1+3*r^2-2*r^3,1+r^3,1+r^3,1-3*r^2-2*r^3,1+r^3,1+r^3]

theorem calibrated (neg t:Bool) (r:ℝ) (a:E) :
   value (branch neg r) t a=listval neg t r a := by
  have hω := root_poly
  have hc : (starRingEnd ℂ) root = -1-root := root_conj
  apply Complex.ofReal_injective
  rw [show (value (branch neg r) t a:ℂ)=_ from ev_selfconj root _ root_conj t a]
  cases neg <;> cases t <;> fin_cases a <;>
    simp [listval,ev,Fw,f,sig,m,Matrix.cons_val,branch,hc] <;> push_cast <;> grind only
def opt (neg t : Bool) (r:ℝ) :=
  match neg,t with
  | false,false => (1-r)^2
  | true,false => min (1-2*r+3*r^2) ((1+r)*(1-2*r))
  | false,true => 1-3*r^2+2*r^3
  | true,true => 1-3*r^2-2*r^3
theorem discrete_min (neg t:Bool) (r:ℝ) (lo:0≤r) (hi:r≤1/2) :
   (∃ a:E, listval neg t r a=opt neg t r) ∧ ∀ a:E, opt neg t r ≤ listval neg t r a := by
  have r2 : 0≤r^2 := sq_nonneg _
  have r3 : 0≤r^3 := pow_nonneg lo 3
  have s2 : r^2≤r := by nlinarith [mul_nonneg lo (show 0≤1-r by linarith)]
  have s3 : r^3≤r^2 := by nlinarith [mul_nonneg r2 (show 0≤1-r by linarith)]
  constructor
  · cases neg <;> cases t
    · exact ⟨3,by rfl⟩
    · exact ⟨3,by rfl⟩
    · by_cases h : 1-2*r+3*r^2 ≤ (1+r)*(1-2*r)
      · exact ⟨2,(min_eq_left h).symm⟩
      · exact ⟨3,(min_eq_right (le_of_not_ge h)).symm⟩
    · exact ⟨3,by rfl⟩
  · intro a
    cases neg <;> cases t <;> fin_cases a <;> simp [opt,listval,Matrix.cons_val]
    all_goals first | (right; nlinarith) | (left; nlinarith) | (apply min_le_of_right_le; nlinarith) | (apply min_le_of_left_le; nlinarith) | nlinarith
theorem optimum (neg t:Bool) (r:ℝ) (lo:0≤r) (hi:r≤1/2) :
    minimum (branch neg r) t=opt neg t r := by
  obtain ⟨a,ha,hb⟩ := minimum_attained (branch neg r) t
  obtain ⟨⟨c,hc⟩,hd⟩ := discrete_min neg t r lo hi
  apply le_antisymm
  · simpa [calibrated,hc] using hb c
  · rw [←ha,calibrated]; exact hd a
theorem reversal (r:ℝ) (lo:0<r) (hi:r<1/3) :
  minimum (branch false r) false < minimum (branch true r) false ∧
  minimum (branch true r) true < minimum (branch false r) true := by
  have H:r≤1/2 := by linarith
  simp only [optimum _ _ r lo.le H,opt,lt_min_iff]
  have h := mul_pos lo (show 0<1-3*r by linarith)
  constructor
  · exact ⟨by nlinarith [sq_pos_of_pos lo], by nlinarith⟩
  · nlinarith [pow_pos lo 3]
theorem sample :
    minimum (branch false (1/4)) false=9/16 ∧ minimum (branch true (1/4)) false=5/8 ∧
    minimum (branch false (1/4)) true=27/32 ∧ minimum (branch true (1/4)) true=25/32 := by
  norm_num [optimum _ _ _ (by norm_num : (0:ℝ)≤1/4) (by norm_num : (1:ℝ)/4≤1/2),opt]
#print axioms optimum
#print axioms reversal
#print axioms sample
end Nielsen.Reversal
