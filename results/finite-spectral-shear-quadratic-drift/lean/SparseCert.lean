import SparseWeights
noncomputable section
namespace Sparse
open PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC
structure Cert where
 a : ℝ
 b : ℝ
 c : ℝ
 A : ℝ
 B : ℝ
 C : ℝ
 s : ℝ
 y : ℝ
 D : ℝ

/-- A and B are schedules; m is the single frame where source phase need not be locked.
The eight numerators and denominator certify a witness by plain rational substitution. -/
def cert (n : Bool) (m : Fin 5) : Cert :=
 match n,m.val with
 | false,0 => ⟨-28,25,-2,-20,20,-4,24,9,4⟩
 | false,1 => ⟨-4,7,1,4,2,-1,-9,9,4⟩
 | false,2 => ⟨-2,0,1,-2,0,0,4,3,2⟩
 | false,3 => ⟨-8,5,2,-8,0,0,0,9,8⟩
 | false,_ => ⟨-3,0,2,3,-9,3,-12,4,3⟩
 | true,0 => ⟨-11,0,2,-5,0,0,10,4,5⟩
 | true,1 => ⟨-4,-3,2,4,-8,2,-2,3,4⟩
 | true,2 => ⟨-12,-1,6,-12,32,-8,-32,17,12⟩
 | true,3 => ⟨-16,-135,52,40,-60,10,90,59,40⟩
 | true,_ => ⟨3,-16,6,3,-9,3,-18,4,3⟩

def spike (m : Fin 5) (s:ℝ) (j:ℕ) : ℝ := if j=m.val then s else 0

theorem cert_feasible (n : Bool) (m : Fin 5) :
 let c:=cert n m
 0<c.D ∧ 4*c.y≤60*c.D ∧ ∀j:Fin 5,
 |spike m c.s j + pol c.a c.b c.c j + enc (SwitchLC.code n) c.y j|≤c.D ∧
 |spike m c.s j + pol c.A c.B c.C j|≤c.D := by
 dsimp only
 cases n <;> fin_cases m <;> refine ⟨by norm_num [cert],by norm_num [cert],?_⟩ <;>
  intro j <;> fin_cases j <;> norm_num [cert,spike,pol,enc,SwitchLC.code]

#print axioms cert_feasible
end Sparse
