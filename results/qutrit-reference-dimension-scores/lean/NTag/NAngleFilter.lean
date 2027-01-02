import NTag.NAnglePhase
import NTag.NResEnd
namespace NTag.Qutrit.Res.Coh
noncomputable section
open scoped BigOperators ComplexConjugate
def jumps {r s} (f:Fin s→Matrix I3 (Fin r) ℂ) (ψ:Matrix I3 (Fin r) ℂ):ℝ :=
 ∑ i,∑ j,if i=j then 0 else probs f (unitEntry j i) ψ
theorem probs_nn {r s} (f:Fin s→Matrix I3 (Fin r) ℂ) (K:Matrix I3 I3 ℂ) (ψ:Matrix I3 (Fin r) ℂ):
 0≤probs f K ψ := by unfold probs en; exact Finset.sum_nonneg fun _ _=>Complex.normSq_nonneg _
theorem jumps_nn {r s} (f:Fin s→Matrix I3 (Fin r) ℂ) (ψ:Matrix I3 (Fin r) ℂ):
 0≤jumps f ψ :=Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>by split <;> first | exact le_rfl | apply probs_nn
theorem true_eq {r s} (R:ℝ) (f:Fin s→Matrix I3 (Fin r) ℂ) (ψ:Matrix I3 (Fin r) ℂ):
 trueContrast 1 R f ψ=probs f (rot R) ψ-(probs f diagD ψ+jumps f ψ)/3 := by
 simp only [trueContrast,sub_self,zero_mul,one_mul,zero_add,rot,diagD,measure_branch,measure_physical,Complex.ofReal_re,jumps]
theorem amp_pull' {r s} (f:Fin s→Matrix I3 (Fin r) ℂ) (ψ:Matrix I3 (Fin r) ℂ) (K:Matrix I3 I3 ℂ) (c:Fin s→ℂ):
 amplitude K ψ (pull f c)=ov (fun k=>amplitude K ψ (f k)) c := by
  simp only [amplitude,ov,vec,pull,Complex.star_def,map_sum,map_mul,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
theorem filter_pure_bound {r s} (R:ℝ) (f:Fin s→Matrix I3 (Fin r) ℂ) (ψ:Matrix I3 (Fin r) ℂ)
 (hψ:frob ψ=1) (hf:IsFilter f) : trueContrast 1 R f ψ≤value (theta R) := by
  let c:=fun k=>amplitude (rot R) ψ (f k)
  have he:probs f (rot R) ψ=en c:=rfl
  have ht:amplitude (rot R) ψ (pull f c)=(en c:ℂ):=by rw [amp_pull'];exact self_ov c
  have hh:=pair_upper R ψ (pull f c) hψ
  rw [ht,Complex.normSq_ofReal,←sq] at hh
  have hd: Sq (amplitude diagD ψ (pull f c))≤probs f diagD ψ*en c := by rw [amp_pull'];exact cauchy_ov _ _
  have hv: 0≤value (theta R):=(val_props _).1.le
  have hf':=mul_le_mul_of_nonneg_left (hf c) hv
  rw [true_eq,he]
  by_cases h:0<en c
  · have H:en c*(en c-probs f diagD ψ/3)≤en c*value (theta R):=by nlinarith
    have :=le_of_mul_le_mul_left H h; linarith [jumps_nn f ψ]
  · linarith [probs_nn f diagD ψ,jumps_nn f ψ]
theorem full_upper {r} (R v:ℝ) (h:v∈TrueScores r 1 R):v≤value (theta R):=by
  obtain ⟨n,s,w,ψ,f,hf,hψ,hw,hs,rfl⟩:=h
  calc _ ≤ ∑ i,w i*value (theta R) := Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (filter_pure_bound R f (ψ i) (hψ i) hf) (hw i)
       _ = _ := by rw [←Finset.sum_mul,hs,one_mul]
theorem single_val_mem {r} (R:ℝ) (ψ φ:Matrix I3 (Fin r) ℂ) (hψ:frob ψ=1) (hφ:frob φ=1):
 trueContrast 1 R (normFilter φ) ψ ∈ TrueScores r 1 R :=
 ⟨1,1,fun _=>1,fun _=>ψ,normFilter φ,one_filter φ hφ,fun _=>hψ,fun _=>zero_le_one,by simp,by simp⟩
theorem single_eval {r} (R:ℝ) (ψ φ:Matrix I3 (Fin r) ℂ):
 trueContrast 1 R (normFilter φ) ψ=Sq (amplitude (rot R) ψ φ)-(Sq (amplitude diagD ψ φ)+off (xmat ψ φ))/3 := by
 rw [true_eq];simp [probs,en,normFilter,jumps,off,amplitude_transfer]
end
end NTag.Qutrit.Res.Coh
