import ReverseFour
namespace Nielsen.Witness
open Matrix Finset
open scoped Matrix
noncomputable section
abbrev IX:=(Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2)
def colM (A B C:Gate4):Matrix IX (Fin 3) ℂ:=fun i j=>![choi4 A i,choi4 B i,choi4 C i] j
def circ (z:ℂ):Matrix (Fin 3) (Fin 3) ℂ:=!![1,z,star z;star z,1,z;z,star z,1]
def ov4 (A B:Gate4):ℂ:=∑ i,star (choi4 A i)*choi4 B i
theorem ov_rev (A B:Gate4):ov4 A B=star (ov4 B A):=by
 simp [ov4,map_sum,star_mul,mul_comm]
theorem ov_diag (A:Gate4)(h:Aᴴ*A=1):ov4 A A=1:=by
 rw [ov4,choi4_trace,h]
 norm_num [Matrix.trace,Matrix.diag,Fintype.card_sum]
set_option maxHeartbeats 1200000 in
theorem gram_physical {z:ℂ}(H:Realized z z z):∃A B C:Gate4,
 Aᴴ*A=1 ∧ Bᴴ*B=1 ∧ Cᴴ*C=1 ∧ (colM A B C)ᴴ*colM A B C=circ z:=by
 obtain ⟨A,B,C,hA,hB,hC,hab,hbc,hca⟩:=H
 change ov4 A B=z at hab
 change ov4 B C=z at hbc
 change ov4 C A=z at hca
 have hba:ov4 B A=star z := by rw [ov_rev B A,hab]
 have hcb:ov4 C B=star z := by rw [ov_rev C B,hbc]
 have hac:ov4 A C=star z := by rw [ov_rev A C,hca]
 refine ⟨A,B,C,hA,hB,hC,?_⟩
 apply Matrix.ext
 intro i j
 fin_cases i <;> fin_cases j
 · exact ov_diag A hA
 · exact hab
 · exact hac
 · exact hba
 · exact ov_diag B hB
 · exact hbc
 · exact hca
 · exact hcb
 · exact ov_diag C hC
theorem circ_eval (z:ℂ) (s:ℝ):
 ((circ z)-(s:ℂ) • (1: Matrix (Fin 3) (Fin 3) ℂ)).det =
 (((1-s)^3 -3*(1-s)*Complex.normSq z+2*(z^3).re : ℝ) : ℂ) := by
 rw [Matrix.det_fin_three]
 simp [circ,Matrix.sub_apply,Matrix.smul_apply]
 apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.normSq_apply,pow_succ] <;> ring
theorem gram_factors {r c:ℝ} (P:Pt r c):∃(z:ℂ) (a b:ℝ) (A B C:Gate4),
 Aᴴ*A=1 ∧ Bᴴ*B=1 ∧ Cᴴ*C=1 ∧ (colM A B C)ᴴ*colM A B C=circ z ∧
 Complex.normSq z=r^2 ∧ (z^3).im≠0 ∧ 0<a ∧ a<b ∧ b<c ∧
 min (a*b) ((2*a^2+b*c)/3)=A2 r c ∧ a*b*c=Q3 r c ∧
 ∀s:ℝ, (((colM A B C)ᴴ*colM A B C)-(s:ℂ) • (1:Matrix (Fin 3) (Fin 3) ℂ)).det=
 (((a-s)*(b-s)*(c-s):ℝ):ℂ):=by
 obtain ⟨z,a,b,H,n,im,pa,ab,bc,_,_,sum,sym,tw,prod,cycle⟩:=P
 obtain ⟨A,B,C,hA,hB,hC,gram⟩:=gram_physical H
 refine ⟨z,a,b,A,B,C,hA,hB,hC,gram,n,im,pa,ab,bc,tw,prod,?_⟩
 intro s
 rw [gram,circ_eval,n]
 congr 1
 nlinarith only [cycle,prod,congrArg (fun v:ℝ=>v*s^2) sum,congrArg (fun v:ℝ=>v*s) sym]
#print axioms ov_rev
#print axioms ov_diag
#print axioms gram_physical
#print axioms circ_eval
#print axioms gram_factors
end
end Nielsen.Witness
