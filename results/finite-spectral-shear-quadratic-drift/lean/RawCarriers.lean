import RawStar
import RawDisk
import RawSchedule
noncomputable section
namespace RawSection
open PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC
open scoped BigOperators
def e1 : Mode := (1,0)
def e2 : Mode := (0,1)
def negm (m : Mode) : Mode := (-m.1,-m.2)
def parallel (m c : Mode) : ℝ := (m.1:ℝ)*c.1+(m.2:ℝ)*c.2
def cross (m c : Mode) : ℝ := (m.1:ℝ)*c.2+(m.2:ℝ)*c.1
def offs (q : ℝ) (c : Mode) : Disp := (q*c.2,q*c.1)
def absolute (v : ℝ) (e : ℕ→ℝ) (j : ℕ) (m : Mode) : ℂ :=
  if m∈axes then (12*v:ℝ)*cis (e j/2)
  else if negm m∈axes then (12*v:ℝ)*cis (-(e j/2)) else 1
def specDrift (v a b d : ℝ) (e : ℕ→ℝ) : QuadLC.Drift where
  o := offs a
  v := offs b
  acc := offs d
  α _ := 0
  ω _ := 0
  β _ := 0
  g j m _ _ := absolute v e j m

theorem spec_gain (v a b d : ℝ) (e : ℕ→ℝ) (m c : Mode) (l : ℤ) (hv : 0<v) :
    relLaw (specDrift v a b d e) m l c 0 0 0 := by
  intro j _
  have hn : absolute v e j m≠0 := by
    unfold absolute; split_ifs <;> simp [mul_ne_zero,ne_of_gt hv]
  change absolute v e j m≠0 ∧ unit (absolute v e j m / absolute v e j m)= _
  refine ⟨hn,?_⟩; rw [div_self hn]; simp [unit,pol,cis]

theorem spec_phase (v a b d : ℝ) (e : ℕ→ℝ) (m c : Mode) (l : ℤ) (j : ℕ) :
    originPhase (qorg (specDrift v a b d e) j) (qang (specDrift v a b d e) j) m l c =
      cross m c * pol a b d j := by
  rw [origin_polynomial]; simp [specDrift,originPhase,offs,dotDisp,pol,cross]; ring

theorem spec_target (a b : ℝ) (m c : Mode) (l : ℤ) :
    H (starDevice a b) m l c = a*parallel m c + b*cross m c := by
  simp [H,starDevice,row,metric,torVec,dotDisp,parallel,cross]; ring

/-- The old true finite-J post-DFT device, for each positive bright sideband
and any fixed hardware direction, with no free factorizability hypotheses. -/
theorem bright_carrier (u : ℕ→ℤ) (a0 off T v a b d : ℝ) (e : ℕ→ℝ) (p : ℤ)
    (m : Mode) (hm : m∈axes) (l : ℤ) (hl : l∈({1,-1}:Finset ℤ)) (c : Mode) (j : ℕ) :
    actualS u (starDevice a0 off) (specDrift v a b d e) T p j m l c =
      (v:ℂ)*cis (-((j:ℝ)*T*a0) - (j:ℝ)*(u j:ℝ)*(2*T*p*a0)*parallel m c)*
      cis ((pol a b d j - (j:ℝ)*(u j:ℝ)*(2*T*p*off))*cross m c)*cis (e j/2) := by
  have hn : narrow (starDevice a0 off) l := six_narrow _ hl
  have hh : 0<(starDevice a0 off).J := by change (0:ℕ)<3; decide
  rw [actualS,physical_factor _ _ _ _ _ _ _ _ hh hn,star_base_bright _ _ _ _ _ hm _ hl,
      spec_phase,spec_target]
  simp only [specDrift,absolute,if_pos hm,Int.cast_mul]
  have hss : (sign j:ℝ)*(sign j:ℝ)=1 := by unfold sign; split <;> norm_num
  push_cast
  rw [show (1/12:ℂ)*cis (-((j:ℝ)*T*a0))*(12*v*cis (e j/2))*
      cis (cross m c * pol a b d ↑j - ↑j * ↑(sign j) *
        (2*T*(↑(sign j)*↑(u j)*↑p)*(a0*parallel m c+off*cross m c))) =
      (v:ℂ)*(cis (-((j:ℝ)*T*a0))*cis (cross m c*pol a b d ↑j - ↑j*↑(sign j)*
        (2*T*(↑(sign j)*↑(u j)*↑p)*(a0*parallel m c+off*cross m c))))*cis (e j/2) by ring]
  rw [mul_assoc (v:ℂ) (cis _) (cis _),←cis_add,←cis_add]
  congr 3
  rcases (show sign j=1 ∨ sign j= -1 by unfold sign; split <;> simp) with h|h <;> rw [h] <;> push_cast <;> ring
end RawSection
