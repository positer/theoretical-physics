import ExactMoment
import RealMetric
open Finset UnitAddTorus
open scoped BigOperators
namespace TorusExact
noncomputable section
open TorusBridge

def probe : Fin 4 → K := ![![1,0],![0,1],![1,1],![1,-1]]

def four (d : ℕ) (a b c : ℝ) : Fin 4 → ℝ :=
  ![MarkedPacket.xRead d a b, MarkedPacket.yRead d b c,
    MarkedPacket.plusRead d a b c, MarkedPacket.minusRead d a b c]

theorem probe_mem (N : ℕ) (hN : 1 ≤ N) (j : Fin 4) : probe j ∈ box N := by
  fin_cases j <;> simp [probe, box, mem_Icc, Pi.le_def, Fin.forall_fin_two] <;> omega

theorem special_width (N : ℕ) (hN : 1 ≤ N) :
    width N 0 = 2*N+1 ∧ width N 1 = 2*N ∧ width N (-1) = 2*N := by
  dsimp [width,upper,lower]; omega

theorem probe_raw (N : ℕ) (hN : 1 ≤ N) (a b c : ℝ) (j : Fin 4) (y : X) :
    3 * obs N a b c (probe j) y = -(wt N)^2 * four (2*N) a b c j := by
  obtain ⟨h₀,h₁,h₂⟩ := special_width N hN
  rw [obs_eq_centered _ _ _ _ _ _ (probe_mem N hN j)]
  fin_cases j <;>
    simp [probe, four, h₀, h₁, h₂, MarkedPacket.xRead, MarkedPacket.yRead,
      MarkedPacket.plusRead, MarkedPacket.minusRead, sub_eq_add_neg] <;> ring

theorem square_entries (N : ℕ) (hN : 1 ≤ N) (a b c a' b' c' : ℝ) (y y' : X)
    (he : ∀ j, obs N a b c (probe j) y = obs N a' b' c' (probe j) y') :
    a^2+b^2=a'^2+b'^2 ∧ a*b+b*c=a'*b'+b'*c' ∧ b^2+c^2=b'^2+c'^2 := by
  let d := 2*N
  have hRaw (j : Fin 4) : four d a b c j = four d a' b' c' j := by
    have hw : -(wt N)^2 ≠ 0 := by simp [wt]; positivity
    apply mul_left_cancel₀ hw
    exact (probe_raw N hN a b c j y).symm.trans
      ((congrArg (fun z : ℝ => 3*z) (he j)).trans (probe_raw N hN a' b' c' j y'))
  have x := hRaw 0
  have yv := hRaw 1
  have p := hRaw 2
  have m := hRaw 3
  change MarkedPacket.xRead d a b = MarkedPacket.xRead d a' b' at x
  change MarkedPacket.yRead d b c = MarkedPacket.yRead d b' c' at yv
  change MarkedPacket.plusRead d a b c = MarkedPacket.plusRead d a' b' c' at p
  change MarkedPacket.minusRead d a b c = MarkedPacket.minusRead d a' b' c' at m
  have hfac : 4*(MarkedPacket.card d:ℝ)^2*(MarkedPacket.card d+1)*
      ((MarkedPacket.card d)^2-1) ≠ 0 := by
    simp only [real_card]
    have hd : 2 ≤ d := by dsimp [d]; omega
    have hr : (2:ℝ) ≤ d := by exact_mod_cast hd
    have hpos : 0 < (d:ℝ)^2-1 := by nlinarith [sq_nonneg ((d:ℝ)-2)]
    positivity
  refine ⟨mul_left_cancel₀ hfac ?_, mul_left_cancel₀ hfac ?_, mul_left_cancel₀ hfac ?_⟩
  · rw [← MarkedPacket.recover11, ← MarkedPacket.recover11, x, yv, p, m]
  · rw [← MarkedPacket.recover12, ← MarkedPacket.recover12, p, m]
  · rw [← MarkedPacket.recover22, ← MarkedPacket.recover22, x, yv, p, m]

/-- Marked, calibrated time and known equal amplitudes on [-N,N]^2.
The packet centers may differ. Equality of four actually observed raw density
coefficient modulus curvatures implies equality of the two PSD matrices. -/
theorem metric_from_measured_density (N : ℕ) (hN : 1 ≤ N)
    (G H : Matrix (Fin 2) (Fin 2) ℝ) (hG : G.PosSemidef) (hH : H.PosSemidef)
    (y z : X)
    (h : ∀ j, obs N (G 0 0) (G 0 1) (G 1 1) (probe j) y =
                 obs N (H 0 0) (H 0 1) (H 1 1) (probe j) z) : G = H := by
  obtain ⟨x,p,q⟩ := square_entries N hN _ _ _ _ _ _ y z h
  have sg : G 1 0 = G 0 1 := by simpa using hG.isHermitian.apply (0 : Fin 2) 1
  have sh : H 1 0 = H 0 1 := by simpa using hH.isHermitian.apply (0 : Fin 2) 1
  apply (TorusBridge.metric_square_injective G H hG hH).mp
  ext i j
  revert i j
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, sg, sh]
  exact ⟨⟨by nlinarith only [x], p⟩, ⟨by nlinarith only [p], by nlinarith only [q]⟩⟩

end
#print axioms probe_mem
#print axioms special_width
#print axioms probe_raw
#print axioms square_entries
#print axioms metric_from_measured_density
end TorusExact
