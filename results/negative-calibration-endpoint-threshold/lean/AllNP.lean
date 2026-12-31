import Actual
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
namespace AllCal
open M0031
noncomputable section
abbrev B (m : ℕ) := Word Bool m
def av (m : ℕ) (p : ℝ) (f : B m → ℝ) := E (flag p) m f
theorem rec_av (m : ℕ) (p : ℝ) (f : B (m+1) → ℝ) :
    av (m+1) p f = (1-p)*av m p (fun c=>f (false,c)) + p*av m p (fun c=>f (true,c)) := by
  simp only [av,E,mean,Fintype.sum_bool,flag,Bool.false_eq_true,ite_false,ite_true]; ring
theorem const_av (m : ℕ) (p a : ℝ) : av m p (fun _=>a)=a :=
  E_const _ (by simp [Fintype.sum_bool,flag]) _ _
theorem scale_av (m : ℕ) (p a : ℝ) (f : B m → ℝ) :
    av m p (fun c=>a*f c)=a*av m p f := E_scale .. 
theorem sub_av (m : ℕ) (p : ℝ) (f g : B m → ℝ) :
    av m p (fun c=>f c-g c)=av m p f-av m p g := by
  simpa [av,sub_eq_add_neg] using (E_add (flag p) m f (fun c=>(-1)*g c)).trans
    (by rw [E_scale]; ring)
theorem mono_av (m : ℕ) {p : ℝ} (hp : 0≤p) (hq : p≤1) (f g : B m → ℝ)
    (h : ∀ c, f c≤g c) : av m p f ≤ av m p g := by
  induction m with
  | zero => exact h ()
  | succ m ih =>
    rw [rec_av,rec_av]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _ (fun c=>h (false,c))) (by linarith))
      (mul_le_mul_of_nonneg_left (ih _ _ (fun c=>h (true,c))) hp)
def cnt : (m : ℕ) → B m → ℕ
| 0, _ => 0
| m+1,(false,c) => cnt m c
| m+1,(true,c) => cnt m c + 1
theorem cnt_le (m : ℕ) (c : B m) : cnt m c ≤ m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih => rcases c with ⟨b,c⟩; cases b <;> dsimp [cnt] <;> specialize ih c <;> omega
def ramp (t : ℝ) (k : ℕ) : ℝ := max 0 (min 1 (t-(k:ℝ)))
theorem ramp01 (t : ℝ) (k : ℕ) : 0 ≤ ramp t k ∧ ramp t k ≤ 1 :=
  ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩
theorem ramp_low {t : ℝ} (ht : 0≤t) {k : ℕ} (hk : k<⌊t⌋₊) : ramp t k=1 := by
  have E : (k:ℝ)+1 ≤ (⌊t⌋₊:ℝ) := by exact_mod_cast hk
  simp [ramp,min_eq_left (by linarith [Nat.floor_le ht] : 1 ≤ t-(k:ℝ))]
theorem ramp_high (t : ℝ) {k : ℕ} (hk : ⌊t⌋₊<k) : ramp t k=0 := by
  have E : (⌊t⌋₊:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast hk
  exact max_eq_left ((min_le_right ..).trans (by linarith [Nat.lt_floor_add_one t]))
theorem tilt (m : ℕ) (x y s r : ℝ) (h0 : (1-y)*s=1-x) (h1 : y*s*r=x)
    (f : B m → ℝ) : av m x f = s^m * av m y (fun c=>r^(cnt m c)*f c) := by
  induction m with
  | zero => simp [av,E,cnt]
  | succ m ih =>
    rw [rec_av,rec_av,ih (fun c=>f (false,c)),ih (fun c=>f (true,c))]
    simp only [cnt,pow_succ]
    have hh : (fun c : B m=>r^(cnt m c)*r*f (true,c))=
      fun c=>r*(r^(cnt m c)*f (true,c)) := by funext c;ring
    rw [hh,scale_av]
    rw [←h0,←h1];ring
theorem ramp_ineq {r t z : ℝ} (hr : 0≤r) (hR : r≤1) (ht : 0≤t)
    (hz : 0≤z ∧ z≤1) (k : ℕ) :
    r^k*(z-ramp t k) ≤ r^⌊t⌋₊*(z-ramp t k) := by
  rcases lt_trichotomy k ⌊t⌋₊ with H|H|H
  · rw [ramp_low ht H];exact mul_le_mul_of_nonpos_right
      (pow_le_pow_of_le_one hr hR H.le) (by linarith [hz.2])
  · rw [H]
  · rw [ramp_high t H,sub_zero]; exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hr hR H.le) hz.1
/-- An arbitrary history-dependent across-shot randomized rule cannot improve on
    the count threshold at x without paying at y. x=0 is allowed. -/
theorem np (m : ℕ) {x y t : ℝ} (hx : 0≤x) (hxy : x≤y) (hy : 0<y)
    (hY : y<1) (ht : 0≤t) (f : B m → ℝ) (hf : ∀ c,0≤f c ∧ f c≤1)
    (h : av m y f ≤ av m y (fun c=>ramp t (cnt m c))) :
    av m x f ≤ av m x (fun c=>ramp t (cnt m c)) := by
  let s := (1-x)/(1-y)
  let r := x/(y*s)
  have hs : 0<s := div_pos (by linarith) (by linarith)
  have h0 : (1-y)*s=1-x := by dsimp [s];field_simp
  have h1 : y*s*r=x := by dsimp [r];field_simp
  have hr : 0≤r := div_nonneg hx (mul_pos hy hs).le
  have hR : r≤1 := by
    apply (div_le_one (mul_pos hy hs)).2
    dsimp [s]; rw [← mul_div_assoc,le_div_iff₀ (by linarith)];nlinarith
  let v := fun c : B m=>ramp t (cnt m c)
  have H := mono_av m hy.le hY.le _ _ (fun c=>ramp_ineq hr hR ht (hf c) (cnt m c))
  change av m y (fun c=>r^(cnt m c)*(f c-v c)) ≤
    av m y (fun c=>r^⌊t⌋₊*(f c-v c)) at H
  rw [scale_av,sub_av] at H
  have H' := H.trans (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr _) (sub_nonpos.mpr h))
  have K := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hs.le m) H'
  rw [← tilt m x y s r h0 h1 (fun c=>f c-v c),sub_av] at K
  exact sub_nonpos.mp K
end
end AllCal
