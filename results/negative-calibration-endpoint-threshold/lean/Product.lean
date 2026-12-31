import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace M0031
noncomputable section
open scoped BigOperators
variable {ι : Type} [Fintype ι]
def mean (q f : ι → ℝ) := ∑ x, q x * f x
@[simp] theorem mean_add (q f g : ι → ℝ) :
    mean q (fun w => f w + g w) = mean q f + mean q g := by
  simp [mean,mul_add,Finset.sum_add_distrib]
@[simp] theorem mean_scale (q f : ι → ℝ) (a : ℝ) :
    mean q (fun w => a * f w) = a * mean q f := by
  simp only [mean,Finset.mul_sum];congr 1;funext w;ring
@[simp] theorem mean_const (q : ι → ℝ) (a : ℝ) :
    mean q (fun _ => a) = (∑ w, q w) * a := by simp [mean,Finset.sum_mul]
def Word (ι : Type) : ℕ → Type
| 0 => Unit
| n+1 => ι × Word ι n
def E (q : ι → ℝ) : (n : ℕ) → (Word ι n → ℝ) → ℝ
| 0, f => f ()
| n+1, f => mean q (fun w => E q n (fun v => f (w,v)))
theorem E_add (q : ι → ℝ) (n : ℕ) (f g : Word ι n → ℝ) :
    E q n (fun v => f v + g v) = E q n f + E q n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [E,ih,mean_add]
theorem E_scale (q : ι → ℝ) (n : ℕ) (a : ℝ) (f : Word ι n → ℝ) :
    E q n (fun v => a * f v) = a * E q n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [E,ih,mean_scale]
theorem E_const (q : ι → ℝ) (hn : ∑ w, q w = 1) (n : ℕ) (a : ℝ) :
    E q n (fun _ => a) = a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [E,ih,mean_const,hn,one_mul]
def LR (z : ι → ℝ) : (n : ℕ) → Word ι n → ℝ
| 0, _ => 1
| n+1, (x,v) => (1+z x) * LR z n v
def score (z : ι → ℝ) : (n : ℕ) → Word ι n → ℝ
| 0, _ => 0
| n+1, (x,v) => z x + score z n v
theorem sep (q a : ι → ℝ) (n : ℕ) (b : Word ι n → ℝ) :
    E q (n+1) (fun p => a p.1 * b p.2) = mean q a * E q n b := by
  change mean q _ = _
  simp only [E_scale,mean]
  simp only [← mul_assoc,← Finset.sum_mul]
theorem firstMoments (q z : ι → ℝ) (hn : ∑ w, q w = 1) (hz : mean q z = 0)
    (n : ℕ) : E q n (LR z n) = 1 ∧ E q n (score z n) = 0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    constructor
    · change E q (n+1) (fun p => (1+z p.1)*LR z n p.2) = _
      rw [sep q (fun x => 1+z x) n (LR z n),mean_add,mean_const,hn,hz,ih.1];ring
    · change mean q (fun x => E q n (fun v => z x + score z n v)) = _
      simp only [E_add,E_const q hn,ih.2,add_zero,hz]
theorem secondMoments (q z : ι → ℝ) (hn : ∑ w, q w = 1) (hz : mean q z = 0)
    (v : ℝ) (hv : mean q (fun w => z w ^ 2) = v) (n : ℕ) :
    E q n (fun x => LR z n x ^ 2) = (1+v)^n ∧
    E q n (fun x => score z n x ^ 2) = (n:ℝ)*v ∧
    E q n (fun x => LR z n x * score z n x) = (n:ℝ)*v := by
  induction n with
  | zero => norm_num [LR,score,E]
  | succ n ih =>
    obtain ⟨l,b⟩ := firstMoments q z hn hz n
    have mm : mean q (fun x => (1+z x)^2) = 1+v := by
      simp_rw [show ∀ t:ℝ, (1+t)^2 = (1 + 2*t) + t^2 by intro t;ring]
      rw [mean_add,mean_add,mean_scale,mean_const,hn,hz,hv];ring
    have mw : mean q (fun x => 1+z x) = 1 := by rw [mean_add,mean_const,hn,hz];ring
    have mz : mean q (fun x => (1+z x)*z x) = v := by
      simp_rw [show ∀ t:ℝ, (1+t)*t=t+t^2 by intro t;ring]
      rw [mean_add,hz,hv,zero_add]
    constructor
    · change E q (n+1) (fun x => ((1+z x.1)*LR z n x.2)^2) = _
      simp only [mul_pow]
      rw [sep q (fun x => (1+z x)^2) n (fun x => LR z n x ^ 2),ih.1,mm,pow_succ];ring
    constructor
    · change mean q (fun x => E q n (fun t => (z x + score z n t)^2)) = _
      simp_rw [show ∀ x y:ℝ, (x+y)^2=(x^2+(2*x)*y)+y^2 by intros;ring]
      simp only [E_add,E_scale,E_const q hn,b,ih.2.1,mul_zero,add_zero,
        mean_add,mean_const,hn,one_mul,hv,Nat.cast_succ];ring
    · change mean q (fun x => E q n (fun t => ((1+z x)*LR z n t)*(z x+score z n t))) = _
      simp_rw [show ∀ a b c d:ℝ, (a*b)*(c+d)=(a*c)*b+a*(b*d) by intros;ring]
      simp only [E_add,E_scale,l,ih.2.2,mul_one,mean_add,mz]
      rw [show mean q (fun x => (1+z x)*((n:ℝ)*v)) = (n:ℝ)*v by
        simp_rw [mul_comm (1+z _)];rw [mean_scale,mw,mul_one]]
      push_cast; ring
def remn (z : ι → ℝ) (n : ℕ) (w : Word ι n) := LR z n w - 1 - score z n w
theorem remainder_squared (q z : ι → ℝ) (hn : ∑ w, q w = 1) (hz : mean q z = 0)
    (v : ℝ) (hv : mean q (fun w => z w ^ 2) = v) (n : ℕ) :
    E q n (fun w => remn z n w ^ 2) = (1+v)^n-1-(n:ℝ)*v := by
  obtain ⟨l,b⟩ := firstMoments q z hn hz n
  obtain ⟨l2,b2,lb⟩ := secondMoments q z hn hz v hv n
  simp_rw [remn,show ∀ l b:ℝ, (l-1-b)^2 = (((l^2+1)+b^2)+(-2)*l)+2*b+(-2)*(l*b) by intros;ring]
  simp only [E_add,E_const q hn,E_scale,l,b,l2,b2,lb];ring
theorem rem_orthogonal (q z : ι → ℝ) (hn : ∑ w, q w = 1) (hz : mean q z = 0)
    (v : ℝ) (hv : mean q (fun w => z w ^ 2) = v) (n : ℕ) :
    E q n (fun w => remn z n w * score z n w) = 0 := by
  obtain ⟨_,b⟩ := firstMoments q z hn hz n
  obtain ⟨_,b2,lb⟩ := secondMoments q z hn hz v hv n
  simp_rw [remn,show ∀ l b:ℝ, (l-1-b)*b=(l*b+(-1)*b)+(-1)*b^2 by intros;ring]
  simp only [E_add,E_scale,lb,b,b2];ring
end
end M0031
