import AllNP
import CalRule
import Mathlib.Tactic.LinearCombination
namespace AllCal
open M0031 UniformTag CalLaw
noncomputable section
def g (p : ℝ) := poly (2*p)
theorem g_eval (p : ℝ) : g p = 576*p^2+168*p-13 := by unfold g poly;ring
def a (p : ℝ) := max (-(g p)) 0
def b (p : ℝ) := max (g p) 0
def L {m} (p : ℝ) (q : B m→ℝ) := a p*(1-av m p q)
def R {m} (p : ℝ) (q : B m→ℝ) := b p*(av m p q)
def risk {m} (p : ℝ) (q : B m→ℝ) := L p q+R p q
def test {m} (q : B m→ℝ) : F m := fun c=>onE (1-q c)
def lowProb (f : W 3 → ℝ) := 1 - sumW 3 (inside f)/12
def lowRule {m} (f : F m) : B m → ℝ := fun c=>lowProb (f c)
theorem admiss_test {m} (q : B m→ℝ) (h : ∀ c,0≤q c ∧ q c≤1) : admissible (test q) :=
  fun c=>onE_valid _ ⟨by linarith [(h c).2],by linarith [(h c).1]⟩
theorem low01 (f : W 3 → ℝ) (hf : valid f) : 0 ≤ lowProb f ∧ lowProb f ≤ 1 := by
  have H := sum_mono (fun _ : W 3=>0) (inside f) (fun w=>by
    by_cases h : hit 3 w <;> simp [inside,h,(hf w).1])
  have G := sum_mono (inside f) present (fun w=>by by_cases h : hit 3 w <;> simp [inside,present,h,(hf w).2])
  rw [sum_zero] at H;rw [size3] at G
  dsimp [lowProb];constructor <;> linarith
theorem av01 (m : ℕ) {p : ℝ} (hp : 0≤p) (hP : p≤1) (f : B m→ℝ)
    (h : ∀ c,0≤f c ∧ f c≤1) : 0≤av m p f ∧ av m p f≤1 := by
  have l:=mono_av m hp hP (fun _=>0) f (fun c=>(h c).1)
  have u:=mono_av m hp hP f (fun _=>1) (fun c=>(h c).2)
  rw [const_av] at l u;exact ⟨l,u⟩
theorem cond_dom (l : ℝ) (hl : 0≤l) (hu : l≤1/3) (f : W 3 → ℝ) (hf : valid f) :
    regret 3 l (onE (1-lowProb f)) ≤ regret 3 l f := by
  let d := poly l /144^3
  have H:=sum_mono (n:=3) (fun w=>max d 0*present w - d*inside f w)
    (fun w=>loss (gap 3 l w) (f w)) (fun w=>by
      by_cases hw : hit 3 w
      · simp [inside,present,hw,gap_c l w hw,loss,d]
      · simpa [inside,present,hw] using (loss_nonneg (d:=gap 3 l w) (hf w)))
  rw [sum_sub,sum_scale,sum_scale,size3,←regret_eq] at H
  rw [conditional_reg _ _ hl hu];dsimp [lowProb,d] at *
  by_cases h : 0≤poly l
  · rw [max_eq_left h];rw [max_eq_left (div_nonneg h (by norm_num))] at H;linarith
  · rw [max_eq_right (le_of_not_ge h)]
    rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (by norm_num))] at H;linarith
theorem jdom (m : ℕ) (p : ℝ) (hp : 0≤p) (hP : p≤1/6) (f : F m) (hf : admissible f) :
    jreg m (2*p) (test (lowRule f)) ≤ jreg m (2*p) f := by
  induction m with
  | zero => exact cond_dom _ (by linarith) (by linarith) _ (hf ())
  | succ m ih =>
    rw [factor,factor]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _ (fun c=>hf (false,c))) (by linarith))
      (mul_le_mul_of_nonneg_left (ih _ (fun c=>hf (true,c))) (by linarith))
theorem exact_reg (m : ℕ) (p : ℝ) (hp : 0≤p) (hP : p≤1/6) (q : B m→ℝ) :
    248832*jreg m (2*p) (test q)=risk p q := by
  induction m with
  | zero =>
    rw [base,show test q ()=onE (1-q ()) by rfl,conditional_reg _ _ (by linarith) (by linarith)]
    simp only [risk,L,R,a,b,g,av,E]
    by_cases h : 0≤poly (2*p)
    · rw [max_eq_left h,max_eq_right (by linarith : -(poly (2*p))≤0)];ring
    · rw [max_eq_right (le_of_not_ge h),max_eq_left (by linarith : 0≤ -(poly (2*p)))];ring
  | succ m ih =>
    rw [factor];simp only [risk,L,R,rec_av] at *
    have H:=ih (fun c=>q (false,c));have G:=ih (fun c=>q (true,c))
    change 248832*((1-(2*p)/2)*jreg m (2*p) (test (fun c=>q (false,c)))+
      (2*p/2)*jreg m (2*p) (test (fun c=>q (true,c))))=_
    linear_combination (1-p)*H+p*G
theorem universal_dom (m : ℕ) (p : ℝ) (hp : 0≤p) (hP : p≤1/6)
    (f : F m) (hf : admissible f) : risk p (lowRule f) ≤ 248832*jreg m (2*p) f := by
  rw [←exact_reg m p hp hP];exact mul_le_mul_of_nonneg_left (jdom m p hp hP f hf) (by norm_num)
end
end AllCal
