import FW.Blind
set_option autoImplicit false
noncomputable section
open Complex
namespace FW
def path9 : Fin 3 → ℂ := ![(Real.sqrt p:ℂ),(Real.sqrt p:ℂ),(Real.sqrt q:ℂ)]
def wind9 : Fin 3 → ℕ := ![0,3,9]
theorem wind9_support : ∀ i,wind9 i ≤ 9 := by decide
theorem path9_norm : energy path9=1 := by
  simp [energy,path9,Fin.sum_univ_succ,root_prob _ p_pos,root_prob _ q_pos]; linarith [prob_total]
theorem rephase_cancel : (p:ℂ)+(p:ℂ)*ζ^3+(q:ℂ)*ζ^9=0 := by
  have h5 : z^5=1 := by rw [z, ←pow_mul,root_reduce]; norm_num
  have h3 : ζ^3=z^3 := by rw [z,←pow_mul]; exact (root_mod _ _).mpr rfl
  have h4 : ζ^9=z^4 := by rw [z,←pow_mul]; exact (root_mod _ _).mpr rfl
  rw [h3,h4]; calc _ = z^3*((p:ℂ)+q*z+p*z^2)+(p:ℂ)*(1-z^5) := by ring
                    _ = _ := by rw [three_cancel,h5]; ring
theorem blind_witness_nine : ∃ E:Effect (Fin 3) Unit, mprob E path9 wind9 5 - mprob E path9 wind9 8=1 := by
  let E := testVector path9 path9_norm
  have A (a:ℕ) (h:∀s, (a*wind9 s)%15=0) : phaseState path9 wind9 a=path9 := by
    funext s; unfold phaseState; rw [root_reduce,h s,pow_zero,one_mul]
  have B (a:ℕ) (h:∀s,(a*wind9 s)%15=(wind9 s)%15) : phaseState path9 wind9 a=phaseState path9 wind9 1 := by
    funext s; simp only [phaseState,one_mul]; rw [(root_mod _ _).mpr (h s)]
  have hz : ip path9 (phaseState path9 wind9 1)=0 := by
    conv_lhs => lhs; rw [←A 0 (by decide)]
    rw [phase_inner _ _ _ _ 1 (by decide)]
    simpa [moment,wind9,path9,Fin.sum_univ_succ,root_prob _ p_pos,root_prob _ q_pos,add_assoc] using rephase_cancel
  have hR : outcome E path9=1 := by simp [E,test_prob,project,ip_self,path9_norm]
  have hZ : outcome E (phaseState path9 wind9 1)=0 := by simp [E,test_prob,project,hz]
  refine ⟨E,?_⟩
  obtain ⟨st,sd,tt,td⟩:=sectors path9 wind9
  rw [mprob,mprob,st,sd,tt,td,A 10 (by decide),A 0 (by decide),B 6 (by decide)]
  norm_num [average,hR,hZ]
end FW
