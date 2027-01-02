import NTag.NResSwitch
import NTag.NResGate
namespace NTag.Qutrit.Res
noncomputable section
open scoped BigOperators ComplexConjugate
theorem hierarchy {t:ℝ} (ht:0<t) : val1 t<val2 t ∧ val2 t<2/3+t := by
  have h:=csq ht.le; unfold sqc at h
  have hn:0≤c t:=Real.sqrt_nonneg _
  have hc:2/3<c t:=by by_contra! k;nlinarith [mul_nonneg (sub_nonneg.mpr k) (show 0≤2/3+c t by linarith),sq_nonneg t]
  have hm:c t<2/3+2*t:=by by_contra! k;nlinarith [mul_nonneg (sub_nonneg.mpr k) (show 0≤2/3+2*t+c t by linarith),sq_nonneg t]
  have h1:=le_max_left (1/3+c t/2) (11/18+t)
  have h2:=le_max_right (1/3+c t/2) (11/18+t)
  simp only [val1,val2,spec]; constructor
  · apply sub_lt_iff_lt_add.mpr
    exact max_lt (by linarith) (max_lt (by linarith) (by linarith))
  · exact max_lt (by linarith) (by linarith)
theorem branch_scaled {r} {z:ℂ} (h:Sq z=1) (K:Matrix I3 I3 ℂ) (ψ:Matrix I3 (Fin r) ℂ):
    branch (z • K) ψ=branch K ψ := by
  have hz:z*star z=1 := by rw [Complex.star_def,Complex.mul_conj,h];norm_num
  ext i j : 1
  simp only [branch,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,star_mul']
  linear_combination ((K*ψ) i.1 i.2 * star ((K*ψ) j.1 j.2)) * hz
theorem target_phase {r} (ψ:Matrix I3 (Fin r) ℂ):
    branch (star omega • Matrix.diagonal diagPhase) ψ=branch (Matrix.diagonal diagPhase) ψ :=
  branch_scaled (phase_unit 2) _ _
private theorem bound_probs {r s} (f:Fin s→Matrix I3 (Fin r) ℂ) (hf:IsFilter f)
  (K:Matrix I3 I3 ℂ) (ψ:Matrix I3 (Fin r) ℂ) (hn:frob (K*ψ)=1): probs f K ψ≤1 := by
  let d:=fun k=>amplitude K ψ (f k)
  have HB (b:Fin s→ℂ) : amplitude K ψ (pull f b)=ov (fun k=>amplitude K ψ (f k)) b := by
    simp only [amplitude,ov,vec,pull,Complex.star_def,map_sum,map_mul,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  have H:amplitude K ψ (pull f d)=ov d d:=HB d
  have h0:=cauchy_ov (vec (K*ψ)) (vec (pull f d))
  rw [en_vec,en_vec,hn,one_mul] at h0
  change Sq (amplitude K ψ (pull f d)) ≤ _ at h0
  rw [H,self_ov] at h0
  simp only [Sq,Complex.normSq_ofReal] at h0
  change en d≤1
  nlinarith [hf d,sq_nonneg (en d-1)]
theorem flat {r} (a:Fin r) {t:ℝ} (ht:t≤0) (hq:0≤2/3+t) :
  IsGreatest (RSet r t) (2/3) := by
  constructor
  · exact ⟨1,1,fun _=>1,fun _=>basis r a,normFilter (basis r a),one_filter _ (basis_norm ..),
      fun _=>basis_norm ..,fun _=>zero_le_one,by simp,by simp [single_eq,basis_value]⟩
  · rintro v ⟨n,s,w,ψ,f,hf,hn,hw,hs,rfl⟩
    calc _ ≤ ∑ i,w i*(2/3) := by
            apply Finset.sum_le_sum; intro i _
            apply mul_le_mul_of_nonneg_left _ (hw i)
            have hI:=bound_probs f hf 1 (ψ i) (by simpa using hn i)
            have hD:=bound_probs f hf (Matrix.diagonal diagPhase) (ψ i) (by simpa [frob,Matrix.diagonal_mul,map_mul,phase_unit] using hn i)
            have hO:0≤∑ x,∑ y,if x=y then 0 else probs f (unitEntry y x) (ψ i) := by
              apply Finset.sum_nonneg;intro x _
              apply Finset.sum_nonneg;intro y _
              split
              · exact le_rfl
              · unfold probs en;exact Finset.sum_nonneg fun _ _=>Complex.normSq_nonneg _
            rw [actual_eq];unfold filt
            linarith [mul_le_mul_of_nonneg_left hI hq,mul_le_mul_of_nonpos_left hD ht]
         _ = _ := by rw [←Finset.sum_mul,hs,one_mul]
end
end NTag.Qutrit.Res
