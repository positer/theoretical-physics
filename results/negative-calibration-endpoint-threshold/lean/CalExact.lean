import CalBern0
import CalBern1
import CalBern2
import CalBern3
import CalBern4
import CalBern5
import CalBern6
import CalBern7
namespace CalLaw
open M0031 UniformTag
noncomputable section
theorem certificates (m : ℕ) (hm : m≤7) (l : ℝ) (hl : 0≤l) (hu : l≤1/3) :
    0≤13*q0 m + poly l*rate m l ∧ 0≤13*q0 m - poly l*(1-rate m l) := by
  have hm_cases : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 := by omega
  rcases hm_cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals constructor
  · exact bern_0_0 l hl hu
  · exact bern_0_1 l hl hu
  · exact bern_1_0 l hl hu
  · exact bern_1_1 l hl hu
  · exact bern_2_0 l hl hu
  · exact bern_2_1 l hl hu
  · exact bern_3_0 l hl hu
  · exact bern_3_1 l hl hu
  · exact bern_4_0 l hl hu
  · exact bern_4_1 l hl hu
  · exact bern_5_0 l hl hu
  · exact bern_5_1 l hl hu
  · exact bern_6_0 l hl hu
  · exact bern_6_1 l hl hu
  · exact bern_7_0 l hl hu
  · exact bern_7_1 l hl hu
theorem upper (m : ℕ) (hm : m≤7) (l : ℝ) (hl : 0≤l) (hu : l≤1/3) :
    jreg m l (rule m (q0 m)) ≤ K m := by
  rw [actual_reg _ _ hl hu,K]
  obtain ⟨h,k⟩ := certificates m hm l hl hu
  by_cases t : 0≤poly l
  · rw [max_eq_left t];nlinarith only [k]
  · rw [max_eq_right (le_of_not_ge t)];linarith only [h]
theorem minimax (m : ℕ) (hm : m≤7) :
    (∃ f : F m, admissible f ∧ ∀ l : ℝ, 0≤l → l≤1/3 → jreg m l f ≤ K m) ∧
    (∀ f : F m, admissible f → ∃ l : ℝ, 0≤l ∧ l≤1/3 ∧ K m ≤ jreg m l f) := by
  refine ⟨⟨_, rule_valid m _ (numbers m).2.2, upper m hm⟩,?_⟩
  intro f hf;rcases le_max_iff.mp (lower m f hf) with h|h
  · exact ⟨0,by norm_num,by norm_num,h⟩
  · exact ⟨1/3,by norm_num,le_rfl,h⟩
def err (m : ℕ) (l : ℝ) (f : F m) := (1-(jointP m l f-jointQ m l f))/2
theorem excess (m : ℕ) (l : ℝ) (f : F m) : err m l f-optimalRisk 3 l=jreg m l f/2 := by
  unfold err jreg optimalRisk;ring
theorem exact_error (m : ℕ) (hm : m≤7) :
    (∃ f : F m, admissible f ∧ ∀ l : ℝ, 0≤l → l≤1/3 → err m l f - optimalRisk 3 l ≤ K m/2) ∧
    (∀ f : F m, admissible f → ∃ l : ℝ, 0≤l ∧ l≤1/3 ∧ K m/2 ≤ err m l f - optimalRisk 3 l) := by
  obtain ⟨⟨f,h,v⟩,w⟩ := minimax m hm
  refine ⟨⟨f,h,?_⟩,?_⟩
  · intro l hl hu;rw [excess];linarith [v l hl hu]
  · intro f hf;obtain ⟨l,hl,hu,k⟩ := w f hf
    exact ⟨l,hl,hu,by rw [excess];linarith⟩
theorem first_calibration : q0 1=155/233 ∧ K 1=(13*155:ℝ)/(233*248832) ∧ K 1<K 0 ∧ K 0=403/10948608 := by
  norm_num [K,q0,u]
end
end CalLaw
