import ProbeDomain
import FiniteNoiseChord
open Set SACQHardware SACQTwoRead SACQTwoRead.FiniteNoise
noncomputable section
namespace FixedMenuGap
def strength (a : Menu) (m : ℝ) :=
  max (|(a 0 3 + 2*m*a 0 4)/4|) (|(a 1 3 + 2*m*a 1 4)/4|)
theorem strength_eq (a : Menu) (ha : a∈allowed) (m : ℝ) :
    menuD (asMenu a ha) m = strength a m := by
  apply le_antisymm
  · apply csSup_le (slopeSet_ne _ m)
    rintro v (rfl|⟨i,rfl⟩)
    · exact (abs_nonneg _).trans (le_max_left _ _)
    · fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
  · exact max_le (slope_le_menuD _ _ (0:Fin 2)) (slope_le_menuD _ _ (1:Fin 2))
def half (a : Menu) (ε m : ℝ) := edge m / max 1 (edge m * strength a m / ε)
theorem half_eq (a : Menu) (ha : a∈allowed) {ε : ℝ} (he : 0<ε) (m : ℝ) :
    half a ε m = reach (asMenu a ha) ε m := by
  unfold half reach
  rw [strength_eq a ha]
  have nn : 0 ≤ strength a m := (abs_nonneg _).trans (le_max_left _ _)
  by_cases z : strength a m=0
  · simp [z]
  · rw [ite_eq_right z]
    have pos := nn.lt_of_ne' z
    by_cases s : edge m * strength a m ≤ ε
    · have t : edge m * strength a m / ε ≤ 1 := (div_le_iff₀ he).2 (by simpa using s)
      rw [max_eq_left t,min_eq_left ((le_div_iff₀ pos).2 s), div_one]
    · have t : 1 ≤ edge m * strength a m / ε := (le_div_iff₀ he).2 (by linarith)
      have ed : edge m ≠ 0 := by intro h; rw [h,zero_mul] at s; linarith
      rw [max_eq_right t,min_eq_right ((div_le_iff₀ pos).2 (by linarith))]
      field_simp
def capped (m h : ℝ) := h / (16*max (1/2) ((15/8-m)^2-h^2))
def cost (ε : ℝ) (a : Menu) (m : ℝ) := capped m (half a ε m)
def risk (ε : ℝ) (a : Menu) := sSup (cost ε a '' Icc (-(3/4):ℝ) (3/4))
theorem cost_eq (a : Menu) (ha : a∈allowed) {ε : ℝ} (he : 0<ε) {m:ℝ} (im:I m) :
    cost ε a m = chord m (reach (asMenu a ha) ε m) := by
  unfold cost
  rw [half_eq a ha he]
  let h := reach (asMenu a ha) ε m
  have h0 : 0≤h := reach_nonneg _ he.le im
  obtain ⟨hl,hr,_⟩ := (reach_iff (asMenu a ha) he.le h0).mp (le_rfl (a:=h))
  have hle : h ≤ 3/4 := by linarith [hl.1,hr.2]
  have base : 9/8 ≤ 15/8-m := by linarith [im.2]
  have t : (1/2:ℝ) ≤ (15/8-m)^2-h^2 := by
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤9/8) base 2, pow_le_pow_left₀ h0 hle 2]
  change capped m h= chord m h
  rw [capped,chord,max_eq_right t]
theorem risk_eq (a : Menu) (ha : a∈allowed) {ε : ℝ} (he : 0<ε) :
    risk ε a = minimax (asMenu a ha) ε := by
  unfold risk minimax
  apply congrArg sSup
  apply Set.image_congr
  exact fun _ hx => cost_eq a ha he hx
theorem continuous_cost (ε : ℝ) : Continuous (fun p : Menu × ℝ => cost ε p.1 p.2) := by
  have hs : Continuous (fun p : Menu × ℝ => strength p.1 p.2) := by unfold strength; fun_prop
  have he : Continuous (fun p : Menu × ℝ => edge p.2) := by unfold edge; fun_prop
  have hhalf : Continuous (fun p : Menu × ℝ => half p.1 ε p.2) := by
    unfold half
    apply Continuous.div he
    · exact continuous_const.max ((he.mul hs).div_const ε)
    · intro p; exact ne_of_gt ((by norm_num : (0:ℝ)<1).trans_le (le_max_left _ _))
  unfold cost capped
  apply Continuous.div hhalf
  · fun_prop
  · intro p; exact (mul_pos (by norm_num) ((by norm_num : (0:ℝ)<1/2).trans_le (le_max_left _ _))).ne'
theorem continuous_risk (ε : ℝ) : Continuous (risk ε) :=
  isCompact_Icc.continuous_sSup (continuous_cost ε)
#print axioms strength_eq
#print axioms half_eq
#print axioms cost_eq
#print axioms risk_eq
#print axioms continuous_risk
end FixedMenuGap
