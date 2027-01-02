import FWNext.Multi
import FW.Singlet
set_option autoImplicit false
noncomputable section
open Complex
namespace FW.Multi
variable {S:Type*} [Fintype S]
def dyad (u:S→ℂ) (s t:S):ℂ := u s*star (u t)
def colorTrace (x:S→ℂ) (f:S→ℕ) (w:ℕ) (s t:S):ℂ :=
 ∑i:Fin 5,∑j:Fin 5,dyad (joint x f w i j) s t
theorem trace_matrix (x:S→ℂ) (f:S→ℕ) (w:ℕ) (s t:S) :
 colorTrace x f w s t=(3/5:ℂ)*dyad (branch x f w false) s t+
                      (2/5:ℂ)*dyad (branch x f w true) s t := by
  have hc:singletCoefficient*star singletCoefficient=(1/5:ℂ) := by
    rw [mul_comm]; change (starRingEnd ℂ) singletCoefficient * singletCoefficient=(1/5:ℂ)
    rw [←Complex.normSq_eq_conj_mul_self,singletWeight]; norm_num
  have H (u:S→ℂ): dyad (singletCoefficient • u) s t=(1/5:ℂ)*dyad u s t := by
    simp only [dyad,Pi.smul_apply,smul_eq_mul,star_mul]
    rw [←hc]; ring
  have Z:dyad (0:S→ℂ) s t=0:=by simp [dyad]
  have ⟨a,b⟩:=phases x f w
  change path x f w 0=branch x f w false at a
  change path x f w 3=branch x f w true at b
  have a1:path x f w 1=path x f w 0:=rfl
  have a2:path x f w 2=path x f w 0:=rfl
  have b4:path x f w 4=path x f w 3:=rfl
  simp [colorTrace,Fin.sum_univ_succ,joint,H,Z,a1,a2,b4,a,b]
  ring
end FW.Multi
