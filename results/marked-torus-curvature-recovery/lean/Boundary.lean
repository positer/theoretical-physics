import Stability
open Matrix
open scoped Matrix.Norms.L2Operator
namespace TorusExact
open TorusBridge
noncomputable section
def bd (t : ℝ) : Mat := mkM 1 0 t
theorem bd_diag (t : ℝ) : bd t = diagonal (![1,t] : Fin 2 → ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bd,mkM]
theorem bd_psd (t : ℝ) (ht : 0≤t) : (bd t).PosSemidef := by
  rw [bd_diag,Matrix.posSemidef_diagonal_iff]
  intro i; fin_cases i <;> simp [ht]
theorem bd_distance (t : ℝ) (ht : 0≤t) : ‖bd t-bd 0‖=t := by
  have d : bd t-bd 0 = Matrix.diagonal (![0,t] : Fin 2 → ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bd,mkM]
  rw [d,Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg ht).mpr
    intro i; fin_cases i <;> simp [Real.norm_eq_abs,abs_of_nonneg ht,ht]
  · simpa [Real.norm_eq_abs,abs_of_nonneg ht] using (norm_le_pi_norm (![0,t]:Fin 2 → ℝ) 1)
theorem bd_measurement (N : ℕ) (hn : 1≤N) (y z : X) (t : ℝ) (ht : 0≤t) :
    ‖calibrate N (reads N (bd t) y - reads N (bd 0) z)‖=(D0 N)*t^2 := by
  have e : calibrate N (reads N (bd t) y - reads N (bd 0) z) =
      ![0,(D0 N)*t^2,(D0 N)*t^2,(D0 N)*t^2] := by
    rw [calibrate_sub,calibrate_measured,calibrate_measured]
    unfold bd
    rw [scaled_model N hn 1 0 t (bd_psd t ht), scaled_model N hn 1 0 0 (bd_psd 0 le_rfl)]
    funext i; fin_cases i <;> simp [vals] <;> ring
  rw [e]
  have h : 0≤D0 N*t^2 := mul_nonneg (parameter_range N hn).1.le (sq_nonneg _)
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg h).mpr
    intro i; fin_cases i <;> simp [Real.norm_eq_abs,abs_of_pos (parameter_range N hn).1,h]
  · have p := norm_le_pi_norm (![0,(D0 N)*t^2,(D0 N)*t^2,(D0 N)*t^2] : Fin 4 → ℝ) 1
    change ‖D0 N*t^2‖ ≤ _ at p
    rwa [Real.norm_eq_abs,abs_of_nonneg h] at p
theorem no_local_lipschitz_at_rank_one (N : ℕ) (hn : 1≤N) (y z : X) (L r : ℝ) (hL : 0<L) (hr : 0<r) :
    ∃ t : ℝ, 0<t ∧ t<r ∧ L*‖calibrate N (reads N (bd t) y - reads N (bd 0) z)‖<‖bd t-bd 0‖ := by
  let t := min (r/2) (1/(2*L*D0 N))
  have hd := (parameter_range N hn).1
  have a : 0<t := lt_min (by positivity) (by positivity)
  have b : t≤r/2 := min_le_left _ _
  have c : t≤1/(2*L*D0 N) := min_le_right _ _
  have d := (le_div_iff₀ (show 0<2*L*D0 N by positivity)).mp c
  refine ⟨t,a,by linarith,?_⟩
  rw [bd_distance t a.le, bd_measurement N hn y z t a.le]
  have hlt : L*D0 N*t<1 := by linarith only [d]
  nlinarith only [mul_lt_mul_of_pos_right hlt a]
theorem no_higher_holder_at_rank_one (N : ℕ) (hn : 1≤N) (y z : X)
    (α L r : ℝ) (ha : 1/2 < α) (hL : 0<L) (hr : 0<r) :
    ∃ t : ℝ, 0<t ∧ t<r ∧
      L*‖calibrate N (reads N (bd t) y - reads N (bd 0) z)‖^α<‖bd t-bd 0‖ := by
  let D := D0 N
  let p := 2*α-1
  let c := L*D^α
  have hD : 0<D := (parameter_range N hn).1
  have hp : 0<p := by dsimp [p]; linarith
  have hc : 0<c := mul_pos hL (Real.rpow_pos_of_pos hD _)
  let b := (1/(2*c))^(1/p)
  have hb : 0<b := Real.rpow_pos_of_pos (by positivity) _
  have hbp : b^p=1/(2*c) := by
    dsimp [b]
    rw [←Real.rpow_mul (by positivity),one_div_mul_cancel hp.ne',Real.rpow_one]
  let t := min (r/2) b
  have ht : 0<t := lt_min (by positivity) hb
  have htt : t≤r/2 := min_le_left _ _
  have htp : t^p≤1/(2*c) := hbp ▸ Real.rpow_le_rpow ht.le (min_le_right _ _) hp.le
  have hct : c*t^p<1 := by
    have hi := (le_div_iff₀ (show 0<2*c by positivity)).mp htp
    linarith only [hi]
  refine ⟨t,ht,by linarith,?_⟩
  rw [bd_distance t ht.le,bd_measurement N hn y z t ht.le]
  change L*(D*t^2)^α<t
  rw [Real.mul_rpow hD.le (sq_nonneg _),←Real.rpow_natCast t 2,
      ←Real.rpow_mul ht.le, Nat.cast_ofNat, show (2:ℝ)*α=p+1 by dsimp [p]; ring,
      Real.rpow_add ht _ _,Real.rpow_one]
  calc _ = (c*t^p)*t := by dsimp [c]; ring
       _ < t := by simpa using mul_lt_mul_of_pos_right hct ht

end
#print axioms bd_diag
#print axioms bd_psd
#print axioms bd_distance
#print axioms bd_measurement
#print axioms no_local_lipschitz_at_rank_one
#print axioms no_higher_holder_at_rank_one
end TorusExact
