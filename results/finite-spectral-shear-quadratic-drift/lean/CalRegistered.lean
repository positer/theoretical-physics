import CalAuthorModel
noncomputable section
namespace CalShear
open PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC RawSection
open scoped BigOperators
/-- The registered common 40-state source on the actual hardware: one
coherent radial edge in each group and zero coherence on the other four. -/
def registered (b : Blocks) : ℂ := if freq b=0 then 1 else 0
theorem registered_bound (b : Blocks) : ‖registered b‖≤1 := by unfold registered; split <;> simp
theorem cfun_registered (ψ : ℕ→ℝ) (hψ : ∀j<5,ψ j=0) : cfun ψ=registered := by
 funext b
 unfold cfun registered coeff
 have hsum : (∑ j∈Finset.range 5,cis ((signedL defaultL b:ℝ)*ψ j) * (zeta 5^(j:ℤ))^(freq b)) =
       ∑ j∈Finset.range 5, (zeta 5^(freq b:ℤ))^j := by
   apply Finset.sum_congr rfl; intro j hj
   rw [hψ j (Finset.mem_range.mp hj),mul_zero,show cis 0=1 by simp [cis],one_mul]
   simp only [zpow_natCast,←pow_mul,Nat.mul_comm j]
 rw [hsum,cyclic_character_sum 5 (by decide)]
 have hh : freq b<5 := b.2.2.isLt
 have hd : (5:ℤ)∣(freq b:ℤ) ↔ freq b=0 := by omega
 change ((if (5:ℤ)∣(freq b:ℤ) then (5:ℂ) else 0)/5) = (if freq b=0 then 1 else 0)
 by_cases hx : freq b=0
 · rw [if_pos (hd.mpr hx),if_pos hx]; norm_num
 · rw [if_neg (fun H=>hx (hd.mp H)),if_neg hx]; norm_num
end CalShear
