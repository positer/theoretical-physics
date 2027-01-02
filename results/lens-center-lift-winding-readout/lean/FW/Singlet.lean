import FW.Geometry
set_option autoImplicit false
noncomputable section
open Complex
namespace FW
variable {S O:Type*} [Fintype S] [Fintype O]
def singletCoefficient : ℂ := (Real.sqrt (1/5:ℝ):ℂ)
theorem singletWeight : normSq singletCoefficient=1/5 := root_prob _ (by norm_num)
/-- The neutral F ⊗ F* input |Φ⟩=Σ_i |i,i*⟩/√5, with path wave x. The companion does not wind.
    Here each pair indexes the actual path-vector slice after the controlled loop. -/
def joint (x:S→ℂ) (f:S→ℕ) (w:ℕ) (i j:Fin 5) : S→ℂ :=
   if i=j then singletCoefficient • path x f w i else 0
theorem energy_scaled (v:S→ℂ) (c:ℂ) : energy (c • v)=normSq c*energy v := by
  simp [energy,normSq_mul,Finset.mul_sum,smul_eq_mul]
theorem joint_normalized (x:S→ℂ) (f:S→ℕ) (w:ℕ) (hx:energy x=1) :
    ∑ i:Fin 5, ∑ j:Fin 5,energy (joint x f w i j)=1 := by
  simp [joint,apply_ite energy,energy_scaled,path_energy,hx,singletWeight,show energy (0:S→ℂ)=0 by simp [energy]]
/-- Common path-only filter K⊗I₅⊗I₅: summing the ordinary Born energies of all color/companion
    outputs traces them out; no independently postulated density weights. -/
theorem singlet_Born (E:Effect S O) (x:S→ℂ) (f:S→ℕ) (w:ℕ) :
    ∑ i:Fin 5,∑ j:Fin 5,outcome E (joint x f w i j)=mprob E x f w := by
  rw [mprob_trace]
  have hz : outcome E 0=0 := by simp [outcome,energy]
  have hh (i:Fin 5) : outcome E (singletCoefficient • path x f w i)=(1/5)*outcome E (path x f w i) := by rw [outcome,map_smul,energy_scaled,singletWeight];rfl
  simp [joint,apply_ite (outcome E),hz,hh,←Finset.mul_sum];ring
end FW
