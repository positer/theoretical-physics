import Sharp
open SACQ SACQHardware
noncomputable section
namespace SACQHardware
theorem zeroNoise (r : ℝ) : achievable 0 r ↔ 0 ≤ r := by
  constructor
  · intro hn
    obtain ⟨c,d,e,B,A,_,k⟩ := (hardwareRisk 0 r (by norm_num)).mp hn
    have z := k 0 0 (by norm_num [I]) (by norm_num [I]) (by norm_num)
    simpa using z
  · intro hr; apply (hardwareRisk 0 r (by norm_num)).mpr
    refine ⟨0,-3,0,4,0,cubicAllowed,?_⟩
    intro t v _ _ h
    have a : |v-t|≤0 := by convert h using 1 <;> ring_nf
    have b : v=t := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm a (abs_nonneg _)))
    rw [b,sub_self,abs_zero];linarith
#print axioms zeroNoise
end SACQHardware
