import Triple
namespace UniformTag
open M0031
noncomputable section
def gap (n : ℕ) (l : ℝ) (v : W n) :=
  weight (law P n l) n v - weight (law Q n l) n v
def TV (n : ℕ) (l : ℝ) := sumW n (fun w=>|gap n l w|)/2
def contrast (n : ℕ) (l : ℝ) (f : W n → ℝ) :=
  E (law P n l) n f - E (law Q n l) n f
def regret (n : ℕ) (l : ℝ) (f : W n → ℝ) := TV n l - contrast n l f
def loss (d s : ℝ) := max d 0 - d*s
def valid {n : ℕ} (f : W n → ℝ) := ∀ v, 0 ≤ f v ∧ f v ≤ 1
theorem sum_sub (n : ℕ) (f g : W n → ℝ) :
    sumW n (fun w=>f w - g w) = sumW n f - sumW n g := by
  have h (w : W n) : f w-g w = f w + (-1)*g w := by ring
  simp_rw [h]; rw [sum_add,sum_scale];ring
theorem gap_zero (n : ℕ) (l : ℝ) : sumW n (gap n l)=0 := by
  unfold gap; rw [sum_sub,weight_sum (law P n l) (sum_p _ _ _) n,weight_sum (law Q n l) (sum_q _ _ _) n];ring
theorem contrast_sum (n : ℕ) (l : ℝ) (f : W n → ℝ) :
    sumW n (fun w=>gap n l w * f w) = contrast n l f := by
  simp only [gap,sub_mul,sum_sub, weighted_sum,contrast]
theorem regret_eq (n : ℕ) (l : ℝ) (f : W n → ℝ) :
    regret n l f = sumW n (fun w=>loss (gap n l w) (f w)) := by
  have identity (d : ℝ) : max d 0=(1/2:ℝ)*(|d|+d) := by
    by_cases h : 0≤d
    · rw [max_eq_left h,abs_of_nonneg h];ring
    · rw [max_eq_right (by linarith),abs_of_nonpos (by linarith)];ring
  simp only [regret,TV,loss,identity,sum_sub,sum_scale,sum_add,gap_zero,
    contrast_sum,add_zero];ring
theorem loss_nonneg {d s : ℝ} (hs : 0≤s ∧ s≤1) : 0≤loss d s := by
  unfold loss; by_cases h : 0 ≤ d
  · rw [max_eq_left h];nlinarith [mul_nonneg h (sub_nonneg.mpr hs.2)]
  · rw [max_eq_right (by linarith)];nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hs.1]
theorem full_atom (n : ℕ) (hn : 3≤n) (l : ℝ) (v : W n) (hv : hit n v) :
    gap n l v = cfac n l * ((12*l)^2+7*(12*l)-13) := by
  rw [gap,atomP n hn l v hv,atomQ n hn l v hv,atom_diff]
def Esize (n : ℕ) : ℝ := 12*(n.choose 3 : ℝ)*4^(n-3)
def B (n : ℕ) (l : ℝ) : ℝ :=
  2*(n.descFactorial 3 : ℝ)/(48*(n:ℝ))^3 * (1-(1+l)/(n:ℝ))^(n-3)
theorem size_pos (n : ℕ) (hn : 3≤n) : 0<Esize n := by
  unfold Esize; positivity [Nat.choose_pos hn]
theorem size_cfac (n : ℕ) (l : ℝ) : Esize n * cfac n l = B n l := by
  unfold Esize cfac back B
  rw [Nat.descFactorial_eq_factorial_mul_choose]; norm_num [Nat.factorial]
  have c : (4:ℝ)^(n-3)*((1-(1+l)/(n:ℝ))/4)^(n-3)=(1-(1+l)/(n:ℝ))^(n-3) := by
    rw [←mul_pow];congr 1;ring
  calc _ = (12*(n.choose 3:ℝ)/(48*(n:ℝ))^3)*((4:ℝ)^(n-3)*((1-(1+l)/(n:ℝ))/4)^(n-3)) := by ring
       _ = _ := by rw [c];ring
theorem event_delta (n : ℕ) (hn : 3≤n) (l : ℝ) :
    E (law P n l) n (fun v=>if hit n v then 1 else 0) -
      E (law Q n l) n (fun v=>if hit n v then 1 else 0) =
    B n l * ((12*l)^2+7*(12*l)-13) := by
  rw [←contrast, ←contrast_sum]
  have pt (v : W n) : gap n l v * (if hit n v then 1 else 0) =
      (cfac n l * ((12*l)^2+7*(12*l)-13)) * (if hit n v then 1 else 0) := by
    by_cases h : hit n v <;> simp [h,full_atom n hn l v]
  simp_rw [pt];rw [sum_scale,event_count,←size_cfac];unfold Esize;ring
theorem endpoint_pair (n : ℕ) (hn : 3≤n) (f : W n → ℝ) (hf : valid f) :
    (13*cfac n 0)*(31*cfac n (1/3))*Esize n ≤
    (13*cfac n 0)*regret n (1/3) f + (31*cfac n (1/3))*regret n 0 f := by
  let a := 13*cfac n 0
  let b := 31*cfac n (1/3)
  have ha : 0<a := by dsimp [a];positivity [cfac_pos n hn (show (0:ℝ)≤1/3 by norm_num)]
  have hb : 0<b := by dsimp [b];positivity [cfac_pos n hn (le_refl (1/3))]
  have pt (v : W n) : a*b*(if hit n v then 1 else 0) ≤
     a*loss (gap n (1/3) v) (f v)+b*loss (gap n 0 v) (f v) := by
    by_cases h : hit n v
    · have g0 : gap n 0 v = -a := by rw [full_atom n hn _ v h];dsimp [a];ring
      have g1 : gap n (1/3) v = b := by rw [full_atom n hn _ v h];dsimp [b];ring
      rw [if_pos h,g0,g1,loss,loss,max_eq_left hb.le,max_eq_right (by linarith : -a≤0)];nlinarith
    · rw [if_neg h,mul_zero];exact add_nonneg (mul_nonneg ha.le (loss_nonneg (hf v))) (mul_nonneg hb.le (loss_nonneg (hf v)))
  have H := sum_mono _ _ pt
  simpa only [sum_scale,event_count,sum_add,←regret_eq,Esize,a,b] using H
theorem lower_bound (n : ℕ) (hn : 3≤n) (f : W n → ℝ) (hf : valid f) :
    (13*B n 0)*(31*B n (1/3))/(13*B n 0+31*B n (1/3)) ≤
        max (regret n 0 f) (regret n (1/3) f) := by
  let a := 13*cfac n 0
  let b := 31*cfac n (1/3)
  have ha : 0<a := by dsimp [a];positivity [cfac_pos n hn (show (0:ℝ)≤1/3 by norm_num)]
  have hb : 0<b := by dsimp [b];positivity [cfac_pos n hn (le_refl (1/3))]
  have hN:=size_pos n hn
  have P0 : 13*B n 0 = Esize n*a := by rw [←size_cfac];dsimp [a];ring
  have P1 : 31*B n (1/3) = Esize n*b := by rw [←size_cfac];dsimp [b];ring
  rw [P0,P1,div_le_iff₀ (by positivity)]
  have H : a*b*Esize n ≤ (a+b)*max (regret n 0 f) (regret n (1/3) f) := calc
    _ ≤ _ := endpoint_pair n hn f hf
    _ ≤ (a+b)*max (regret n 0 f) (regret n (1/3) f) := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right ..) ha.le) (mul_le_mul_of_nonneg_left (le_max_left ..) hb.le)
  convert mul_le_mul_of_nonneg_left H hN.le using 1 <;> ring
theorem bound_positive (n : ℕ) (hn : 3≤n) :
    0 < (13*B n 0)*(31*B n (1/3))/(13*B n 0+31*B n (1/3)) := by
  rw [←size_cfac,←size_cfac]
  positivity [size_pos n hn,cfac_pos n hn (show (0:ℝ)≤1/3 by norm_num),cfac_pos n hn (le_refl (1/3))]
end
end UniformTag
