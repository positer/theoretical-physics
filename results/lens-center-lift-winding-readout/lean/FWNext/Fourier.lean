import FWNext.Multi
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Complex
namespace FW.Multi
def flat (n:ℕ) (_:Fin n):ℂ := (Real.sqrt (1/n:ℝ):ℂ)
theorem flat_weight {n:ℕ} (i:Fin n) : normSq (flat n i)=1/n := root_prob _ (by positivity)
theorem flat_norm {n:ℕ} (h:0<n) : energy (flat n)=1 := by
  simp [energy,flat_weight,show (n:ℝ)≠0 by exact_mod_cast h.ne']
theorem flat_zero (n d j:ℕ) (nr:¬15∣j*d) (rr:15∣j*d*n) :
 moment (flat n) (fun i=>d*i.val) j=0 := by
  let z:=ζ^(j*d)
  have h1:z≠1:=fun h=>nr ((primitive.pow_eq_one_iff_dvd _).mp h)
  have h2:z^n=1:=by rw [show z=ζ^(j*d) from rfl,←pow_mul];exact (primitive.pow_eq_one_iff_dvd _).mpr rr
  have hh:=geom_sum_mul z n
  rw [h2,sub_self] at hh
  have hz:∑ i:Fin n,z^i.val=0 := by simpa [Fin.sum_univ_eq_sum_range] using (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr h1)
  simp only [moment,flat_weight,←Nat.mul_assoc,pow_mul,←Finset.mul_sum]
  simpa [z,pow_mul] using congrArg (fun a:ℂ=>(↑(1/n:ℝ):ℂ)*a) hz
end FW.Multi
