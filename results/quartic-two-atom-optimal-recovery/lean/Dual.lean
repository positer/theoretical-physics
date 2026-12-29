import Signed
import Root
open SACQ SACQHardware SACQChord SACQActual SACQDecoder SACQGate SACQClosed SACQBranch
noncomputable section
namespace SACQOuter
def W (v : ℝ) := v+v^3
def Cl (t B A : ℝ) := ell t*(B+(ell t-3/2)*A)/4
def Cr (t B A : ℝ) := rho t*(B+(3/2-rho t)*A)/4
theorem repr (t B A : ℝ) : margin B A t = min (Cl t B A) (Cr t B A) := by
  unfold margin Cl Cr; congr 1; ring
def zB (v : ℝ) := z3 v/zc v
def zA (v : ℝ) := z4 v/zc v
theorem zvalid {v : ℝ} (v0 : 0≤v) (vu : v≤1/3) :
    0≤1-2*v-v^2 ∧ 0<zc v ∧ 0≤zA v := by
  have vv:=pow_le_pow_left₀ v0 vu 2
  have f:=pow_le_pow_left₀ v0 vu 4
  have h : 0<zc v := by unfold zc; exact mul_pos (by nlinarith) (sq_pos_of_pos (by nlinarith))
  exact ⟨by nlinarith,h,div_nonneg (by unfold z4; positivity) h.le⟩
def weight (t l : ℝ) := l*ell t+(1-l)*rho t
def balance (t l v : ℝ) := l*ell t*(ell t-3/2)+(1-l)*rho t*(3/2-rho t)=weight t l * W v
theorem mix (t l v B A : ℝ) (bal : balance t l v) :
   l*Cl t B A+(1-l)*Cr t B A=weight t l*(B+W v*A)/4 := by
  unfold Cl Cr balance weight at *
  linear_combination (A/4)*bal
theorem dominates (t l v : ℝ) (l0 : 0≤l) (lu : l≤1)
    (wt : 0≤weight t l) (bal : balance t l v)
    (v0 : 0≤v) (vu : v≤1/3)
    (active : l*Cl t (zB v) (zA v)+(1-l)*Cr t (zB v) (zA v)=margin (zB v) (zA v) t)
    (c d e B A : ℝ) (bounded : hw c d e B A) : margin B A t ≤ margin (zB v) (zA v) t := by
  have hl : margin B A t≤Cl t B A := by rw [repr]; exact min_le_left _ _
  have hr : margin B A t≤Cr t B A := by rw [repr]; exact min_le_right _ _
  have s:=zSupports v v0 (zvalid v0 vu).1 c d e B A bounded
  have h : B+W v*A≤zB v+W v*zA v := by
    unfold W zB zA; convert s using 1; ring
  calc
    _ ≤ l*Cl t B A+(1-l)*Cr t B A := by
      nlinarith only [mul_le_mul_of_nonneg_left hl l0,mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr lu)]
    _ = _ := mix t l v B A bal
    _ ≤ weight t l*(zB v+W v*zA v)/4 := by gcongr
    _ = _ := (mix t l v (zB v) (zA v) bal).symm
    _ = _ := active

/-- Sharp global outer certificate, quantifying over *all* pointwise bounded
quartics, all physical two-atom priors, all estimators and all closed noise. -/
theorem outerCertificate (t l v ε : ℝ) (tp : 0<t) (tu : t<1) (e0 : 0≤ε)
    (l0 : 0≤l) (lu : l≤1) (wt : 0≤weight t l) (bal : balance t l v)
    (v0 : 0≤v) (vu : v≤1/3) (strict : 3*zA v/2<zB v)
    (active : l*Cl t (zB v) (zA v)+(1-l)*Cr t (zB v) (zA v)=margin (zB v) (zA v) t) :
    achievable ε (t/63) ↔ 2*ε≤margin (zB v) (zA v) t := by
  constructor
  · intro h
    obtain ⟨c,d,e,B,A,B0,hh,pair⟩ := (physicalNormalize ε (t/63) e0).mp h
    exact (closedNecessary B0 e0 tp tu pair).trans (dominates t l v l0 lu wt bal v0 vu active c d e B A hh)
  · intro h
    exact ⟨_,_,_,_,_,zContinuousHardware v v0 (zvalid v0 vu).1,
      (exactFixed _ _ _ _ _ ε t e0 tp tu (zvalid v0 vu).2.2 strict).mpr h⟩

#print axioms repr
#print axioms zvalid
#print axioms mix
#print axioms dominates
#print axioms outerCertificate
end SACQOuter
