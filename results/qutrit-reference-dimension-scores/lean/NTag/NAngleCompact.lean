import NTag.NAngleRank
import Mathlib.Topology.Instances.Matrix
namespace NTag.Qutrit.Res.Coh
noncomputable section
open scoped BigOperators ComplexConjugate
def singleC {r} (R:ℝ) (ψ φ:Matrix I3 (Fin r) ℂ) := trueContrast 1 R (normFilter φ) ψ
theorem single_scale {r} (R:ℝ) (ψ φ:Matrix I3 (Fin r) ℂ) (z:ℂ):
 singleC R ψ (z • φ)=Sq z *singleC R ψ φ := by
 simp [singleC,true_eq,probs,en,normFilter,jumps,amp_scaled,Sq,Complex.star_def,Finset.mul_sum,mul_sub,mul_add,←mul_div_assoc,mul_ite]
theorem compress {r s} (R:ℝ) (ψ:Matrix I3 (Fin r) ℂ) (f:Fin s→Matrix I3 (Fin r) ℂ) :
 let c:=fun k=>amplitude (rot R) ψ (f k)
 en c*trueContrast 1 R f ψ ≤ singleC R ψ (pull f c) := by
 dsimp only
 let c:=fun k=>amplitude (rot R) ψ (f k)
 have h0:Sq (amplitude (rot R) ψ (pull f c))=(en c)^2 := by
   rw [amp_pull',self_ov];simp [Sq,pow_two,c]
 have bound (K:Matrix I3 I3 ℂ):Sq (amplitude K ψ (pull f c)) ≤en c*probs f K ψ := by
   rw [amp_pull',mul_comm];exact cauchy_ov _ _
 have ho:(∑i,∑j,if i=j then 0 else Sq (amplitude (unitEntry j i) ψ (pull f c)))≤en c*jumps f ψ := by
   simp only [jumps,Finset.mul_sum,mul_ite,mul_zero]
   exact Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>by split <;> first | exact le_rfl | apply bound
 have he:probs f (rot R) ψ=en c:=rfl
 simp only [amplitude_transfer] at ho
 change en c*trueContrast 1 R f ψ≤_
 rw [true_eq,he,singleC,single_eval,h0]
 change _≤(en c)^2-(Sq (amplitude diagD ψ (pull f c)) + ∑i,∑j,if i=j then 0 else Sq (xmat ψ (pull f c) i j))/3
 nlinarith [bound diagD]
theorem one_filter_sub {r} (φ:Matrix I3 (Fin r) ℂ) (hp:frob φ≤1):IsFilter (normFilter φ) := by
 intro c
 have h:pull (normFilter φ) c = c 0 • φ := by ext i j : 1;simp [pull,normFilter]
 rw [h,scale_frob];simpa [en] using mul_le_mul_of_nonneg_left hp (Complex.normSq_nonneg (c 0))
theorem compact_frob {r} (a:ℝ) (ha:0≤a) (isEq:Bool):
 IsCompact {X:Matrix I3 (Fin r) ℂ|if isEq then frob X=a else frob X≤a} := by
 have hf:Continuous (frob (m:=3) (n:=r)):=by unfold frob; fun_prop
 apply (isCompact_closedBall (0:ℂ) (Real.sqrt a)).matrix.of_isClosed_subset
 · cases isEq <;> simp <;> first | exact isClosed_eq hf continuous_const | exact isClosed_le hf continuous_const
 · intro X h i j
   have hle:frob X≤a:=by cases isEq <;> simp at h <;> first | exact h | exact h.le
   have m:=Finset.single_le_sum (fun k (_:k∈Finset.univ)=>Complex.normSq_nonneg (X i k)) (Finset.mem_univ j)
   have n:=Finset.single_le_sum (fun k (_:k∈Finset.univ)=>Finset.sum_nonneg fun l (_:l∈Finset.univ)=>Complex.normSq_nonneg (X k l)) (Finset.mem_univ i)
   have q:Sq (X i j)≤a:=m.trans (n.trans hle)
   simpa [Metric.mem_closedBall,dist_zero_right,Real.le_sqrt (norm_nonneg _) ha,←Complex.normSq_eq_norm_sq] using q
theorem compact_realised {r} (a:Fin r) (R:ℝ): ∃ ψ φ:Matrix I3 (Fin r) ℂ, frob ψ=1 ∧ frob φ≤1 ∧ IsGreatest (TrueScores r 1 R) (singleC R ψ φ) := by
 let S:Set (Matrix I3 (Fin r) ℂ):={X|frob X=1}
 let T:Set (Matrix I3 (Fin r) ℂ):={X|frob X≤1}
 have hS:IsCompact S := by simpa [S] using compact_frob (r:=r) 1 (by norm_num) true
 have hT:IsCompact T := by simpa [T] using compact_frob (r:=r) 1 (by norm_num) false
 let ψ₀:Matrix I3 (Fin r) ℂ:=fun i j=>if i=0 ∧ j=a then 1 else 0
 have hp0:ψ₀∈S:=by change frob ψ₀=1;simp [ψ₀,frob,ite_and,apply_ite Sq]
 have hz:(0:Matrix I3 (Fin r) ℂ)∈T:=by change frob _≤1;simp [frob]
 have cont:Continuous (fun z:Matrix I3 (Fin r) ℂ × Matrix I3 (Fin r) ℂ=>singleC R z.1 z.2):=by
   simp only [singleC,single_eval,amplitude,ov,vec,Matrix.mul_apply,off,xmat_entry]
   simp [Fin.sum_univ_three]
   fun_prop
 obtain ⟨z,hzS,opt⟩:=(hS.prod hT).exists_isMaxOn (show (S ×ˢ T).Nonempty from ⟨(ψ₀,0),hp0,hz⟩) cont.continuousOn
 let V:=singleC R z.1 z.2
 have upper (ψ φ:Matrix I3 (Fin r) ℂ) (hψ:frob ψ=1) (hφ:frob φ≤1):singleC R ψ φ≤V := isMaxOn_iff.mp opt (ψ,φ) ⟨hψ,hφ⟩
 have v0:0≤V:=by simpa [singleC,single_eval,amplitude,ov,vec,off,xmat_entry] using upper ψ₀ 0 hp0 hz
 have all (s) (f:Fin s→Matrix I3 (Fin r) ℂ) (ψ:Matrix I3 (Fin r) ℂ) (hf:IsFilter f) (hp:frob ψ=1):trueContrast 1 R f ψ≤V:=by
   let c:=fun k=>amplitude (rot R) ψ (f k)
   by_cases hc:0<en c
   · let u:ℂ:=((Real.sqrt (en c))⁻¹:ℝ)
     have hu:Sq u *en c=1:=by simp [u,Complex.normSq_ofReal,←sq,inv_pow,Real.sq_sqrt hc.le,hc.ne']
     have hn:frob (u • pull f c)≤1 := by rw [scale_frob,←hu];exact mul_le_mul_of_nonneg_left (hf c) (Complex.normSq_nonneg _)
     have H:=upper ψ (u • pull f c) hp hn
     rw [single_scale] at H
     have G:=compress R ψ f;change en c*_≤singleC R ψ (pull f c) at G
     have A:=mul_le_mul_of_nonneg_left G (Complex.normSq_nonneg u)
     rw [←mul_assoc,hu,one_mul] at A
     exact A.trans H
   · have he:probs f (rot R) ψ=en c:=rfl
     rw [true_eq,he];linarith [probs_nn f diagD ψ,jumps_nn f ψ]
 refine ⟨z.1,z.2,hzS.1,hzS.2,?_,?_⟩
 · exact ⟨1,1,fun _=>1,fun _=>z.1,normFilter z.2,one_filter_sub z.2 hzS.2,fun _=>hzS.1,fun _=>zero_le_one,by simp,by simp [V,singleC]⟩
 · rintro v ⟨n,s,w,ψ,f,hf,hψ,hw,hh,rfl⟩
   calc _ ≤ ∑i,w i*V := Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (all s f (ψ i) hf (hψ i)) (hw i)
        _ = _ :=by rw [←Finset.sum_mul,hh,one_mul]
theorem compact_max {r} (a:Fin r) (R:ℝ): ∃V, IsGreatest (TrueScores r 1 R) V := by
 obtain ⟨ψ,φ,_,_,h⟩:=compact_realised a R
 exact ⟨_,h⟩
theorem value_one_iff (t:ℝ):value t=1 ↔ Real.cos t≤0 := by
 constructor
 · intro h;have H:=(val_props t).2;rw [h] at H
   have hz : max (Real.cos t) 0=0 := by nlinarith
   exact (le_max_left _ _).trans_eq hz
 · intro h;rw [value,max_eq_right h];norm_num [sqrt_four_real]
theorem full_perfect (R:ℝ):1∈TrueScores 3 1 R ↔ Real.cos (theta R)≤0:=by
 constructor
 · intro h;exact (value_one_iff _).1 (le_antisymm (value_le_one _) (full_upper R 1 h))
 · intro h;have k:=(true_full R).1; rwa [(value_one_iff _).2 h] at k
theorem two_perfect_all (R:ℝ):1∈TrueScores 2 1 R ↔ Real.cos (theta R)=0 ∨ Real.cos (theta R)= -1 :=by
 by_cases h:Real.cos (theta R)<0
 · rw [two_perfect_iff h,or_iff_right (ne_of_lt h)]
 · have hc:=le_of_not_gt h
   constructor
   · intro hv; exact Or.inl (le_antisymm ((value_one_iff _).1 (le_antisymm (value_le_one _) (full_upper R 1 hv))) hc)
   · rintro (z|z)
     · have e:=(true_two_acute R hc).1; rwa [(value_one_iff _).2 z.le] at e
     · exact (true_two_pi R z).1
theorem strict_two (R:ℝ) (hc:Real.cos (theta R)<0) (hn:Real.cos (theta R)≠ -1):
 ∃V,IsGreatest (TrueScores 2 1 R) V ∧ V<1 := by
 obtain ⟨V,h⟩:=compact_max (0:Fin 2) R
 refine ⟨V,h,lt_of_le_of_ne ((full_upper R V h.1).trans (value_le_one _)) ?_⟩
 rintro rfl; exact no2 hc hn h.1
theorem strict_one (R:ℝ):∃V,IsGreatest (TrueScores 1 1 R) V ∧ V<1 := by
 obtain ⟨V,h⟩:=compact_max (0:Fin 1) R
 refine ⟨V,h,lt_of_le_of_ne ((full_upper R V h.1).trans (value_le_one _)) ?_⟩
 rintro rfl;exact no1 R h.1
end
end NTag.Qutrit.Res.Coh
