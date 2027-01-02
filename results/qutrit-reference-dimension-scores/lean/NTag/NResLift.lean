import NTag.NResFilter

namespace NTag.Qutrit.Res
noncomputable section
open scoped BigOperators
def PSet (r:ℕ) (t:ℝ):Set ℝ := {v | ∃ψ φ:Matrix I3 (Fin r) ℂ, frob ψ=1 ∧ frob φ=1 ∧ tauScore t (xmat ψ φ)=v}
def RSet (r:ℕ) (t:ℝ):Set ℝ := {v | ∃ n s:ℕ,∃ w:Fin n→ℝ,∃ ψ:Fin n→Matrix I3 (Fin r) ℂ,
    ∃ f:Fin s→Matrix I3 (Fin r) ℂ,IsFilter f ∧ (∀ i,frob (ψ i)=1) ∧
    (∀ i,0≤w i) ∧ (∑ i,w i)=1 ∧ (∑ i,w i*actual t f (ψ i))=v}
theorem subnorm {t V:ℝ} {r:ℕ} (hM:IsGreatest (PSet r t) V)
    (ψ φ:Matrix I3 (Fin r) ℂ) (hψ:frob ψ=1) : tauScore t (xmat ψ φ) ≤ V * frob φ := by
  have hn : 0 ≤ frob φ := Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>Complex.normSq_nonneg _
  by_cases hz : frob φ=0
  · have he : en (vec φ)=0 := (en_vec φ).trans hz
    have hφ : φ=0 := by
      ext i j : 1
      exact Complex.normSq_eq_zero.mp (le_antisymm ((Finset.single_le_sum
        (fun (k:I3 × Fin r) (_ : k∈Finset.univ)=>Complex.normSq_nonneg (vec φ k))
        (Finset.mem_univ (i,j))).trans he.le) (Complex.normSq_nonneg _))
    simp [hφ,tauScore,xmat,tr0,pos,off,frob,Sq]
  · let z:ℂ := ((Real.sqrt (frob φ))⁻¹ : ℝ)
    have hmul : Sq z * frob φ=1 := by
      simp only [z,Sq,Complex.normSq_ofReal,←sq,inv_pow,Real.sq_sqrt hn,inv_mul_cancel₀ hz]
    have hv:=hM.2 (show tauScore t (xmat ψ (z • φ)) ∈ PSet r t from
      ⟨ψ,z • φ,hψ,(scale_frob z φ).trans hmul,rfl⟩)
    have he:xmat ψ (z • φ)=star z • xmat ψ φ :=by simp [xmat,Matrix.conjTranspose_smul]
    rw [he] at hv
    have hscale:tauScore t (star z • xmat ψ φ)=Sq z*tauScore t (xmat ψ φ):=by
      have ho:off (star z • xmat ψ φ) = Sq z * off (xmat ψ φ) := by
        simp only [off,Matrix.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum,mul_ite,mul_zero,Complex.star_def,Complex.normSq_conj]
      rw [tauScore,tauScore,ho];simp only [scale_trace,pos,scale_mom,map_mul,Complex.star_def,Complex.normSq_conj];ring
    rw [hscale] at hv
    calc _ = (Sq z * tauScore t (xmat ψ φ))*frob φ := by linear_combination -(tauScore t (xmat ψ φ))*hmul
         _ ≤ V*frob φ := mul_le_mul_of_nonneg_right hv hn
theorem lift_max {r:ℕ} {t V:ℝ} (ht:0≤t) (hV:0≤V) (h:IsGreatest (PSet r t) V):
  IsGreatest (RSet r t) V:=by
  constructor
  · obtain ⟨ψ,φ,hψ,hφ,hv⟩:=h.1
    exact ⟨1,1,fun _=>1,fun _=>ψ,normFilter φ,one_filter φ hφ,fun _=>hψ,
      fun _=>zero_le_one,by simp,by simp [single_eq,hv]⟩
  · rintro q ⟨n,s,w,ψ,f,hf,hψ,hw,hs,rfl⟩
    calc
      _ ≤ ∑ i,w i*V := Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (filter_lift ht hV _ f hf (fun φ=>subnorm h _ φ (hψ i))) (hw i))
      _ = V := by rw [←Finset.sum_mul,hs,one_mul]
end
end NTag.Qutrit.Res
