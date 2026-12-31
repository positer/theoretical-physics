import Product
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

namespace M0031
noncomputable section
open scoped BigOperators
abbrev Cell := Bool × Bool
abbrev Obs := Bool × Cell
def P : Cell → ℝ
| (false,false) => 27/48 | (false,true) => 9/48 | (true,false) => 9/48 | (true,true) => 3/48
def Q : Cell → ℝ
| (false,false) => 28/48 | (false,true) => 8/48 | (true,false) => 8/48 | (true,true) => 4/48
def flag (s : ℝ) (t : Bool) := if t then s else 1-s
def joint (a s b : ℝ) (d : Cell → ℝ) (x : Obs) :=
  a * flag s x.1 * d x.2 + (1-a) * flag b x.1 / 4
def p (a s b : ℝ) := joint a s b P
def q (a s b : ℝ) := joint a s b Q
def delta (x : Cell) := P x-Q x
def tv (p q : Obs → ℝ) := (∑ x, |p x - q x|)/2
def zfun (p q : Obs → ℝ) (x : Obs) := p x/q x - 1
def var (a s b : ℝ) := a^2 * ∑ i : Cell, (delta i)^2 *
    (s^2 / q a s b (true,i) + (1-s)^2 / q a s b (false,i))
theorem sum_p (a s b : ℝ) : ∑ x, p a s b x = 1 := by
  simp [Fintype.sum_prod_type,p,joint,flag,P];ring
theorem sum_q (a s b : ℝ) : ∑ x, q a s b x = 1 := by
  simp [Fintype.sum_prod_type,q,joint,flag,Q];ring
theorem diff (a s b : ℝ) (x : Obs) :
    p a s b x - q a s b x = a*flag s x.1 * delta x.2 := by
  simp only [p,q,joint,delta];ring
theorem abs_delta (x : Cell) : |delta x| = 1/48 := by
  obtain ⟨i,j⟩ := x;cases i <;> cases j <;> norm_num [delta,P,Q]
theorem delta_const : (∑ i : Cell, (delta i)^2 / (1/4 : ℝ)) = 1/144 := by
  norm_num [Fintype.sum_prod_type,Fintype.sum_bool,delta,P,Q]
theorem flag_nonneg {s : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) (f : Bool) : 0 ≤ flag s f := by
  cases f <;> simp [flag,hs.1,sub_nonneg.mpr hs.2]
theorem density_valid {a s b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1)
    (hb : 0 ≤ b ∧ b ≤ 1) (x : Obs) : 0 ≤ p a s b x ∧ 0 ≤ q a s b x := by
  have D (i : Cell) : 0 < P i ∧ 0 < Q i := by
    obtain ⟨i,j⟩ := i;cases i <;> cases j <;> norm_num [P,Q]
  have h := flag_nonneg hs x.1
  have k := flag_nonneg hb x.1
  dsimp only [p,q,joint]
  constructor <;> positivity [ha.1,sub_nonneg.mpr ha.2,(D x.2).1,(D x.2).2]
theorem denom_pos {a s b : ℝ} (ha : 0 < a ∧ a < 1) (hs : 0 < s ∧ s ≤ 1)
    (hb : 0 ≤ b ∧ b < 1) (x : Obs) : 0 < q a s b x := by
  have D (i : Cell) : 0 < Q i := by
    obtain ⟨i,j⟩ := i;cases i <;> cases j <;> norm_num [Q]
  obtain ⟨f,i⟩ := x
  cases f <;> simp [q,joint,flag] <;>
    positivity [ha.1,sub_pos.mpr ha.2,hs.1,sub_nonneg.mpr hs.2,hb.1,sub_pos.mpr hb.2,D i]
theorem one_tv {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s ∧ s ≤ 1) (b : ℝ) :
    tv (p a s b) (q a s b) = a/24 := by
  have cell (x : Obs) : |p a s b x - q a s b x| = a*flag s x.1 /48 := by
    rw [diff,abs_mul,abs_delta,abs_of_nonneg (mul_nonneg ha (flag_nonneg hs _))];ring
  simp only [tv,cell,Fintype.sum_prod_type,Fintype.sum_bool,flag];simp;ring
theorem zratio (p q : Obs → ℝ) (hq : ∀ x, 0 < q x) (x : Obs) :
    zfun p q x = (p x-q x)/q x := by
  unfold zfun; field_simp [ne_of_gt (hq x)]
theorem centered (a s b : ℝ) (hq : ∀ x, 0 < q a s b x) :
    mean (q a s b) (zfun (p a s b) (q a s b)) = 0 := by
  have cell (x : Obs) : q a s b x * zfun (p a s b) (q a s b) x = p a s b x - q a s b x := by
    rw [zratio _ _ hq];field_simp [ne_of_gt (hq x)]
  simp only [mean,cell,Finset.sum_sub_distrib,sum_p,sum_q,sub_self]
theorem chi_exact (a s b : ℝ) (hq : ∀ x, 0 < q a s b x) :
    mean (q a s b) (fun x => zfun (p a s b) (q a s b) x ^ 2) = var a s b := by
  have cell (x : Obs) :
    q a s b x * zfun (p a s b) (q a s b) x ^ 2 =
      a^2 * (delta x.2)^2 * (flag s x.1)^2 / q a s b x := by
    rw [zratio _ _ hq,diff];field_simp [ne_of_gt (hq x)]
  simp only [mean,cell,var,Fintype.sum_prod_type,Fintype.sum_bool,flag];simp;ring
theorem actual_remainder (a s b : ℝ) (hq : ∀ x, 0 < q a s b x) (n : ℕ) :
    E (q a s b) n (fun w => remn (zfun (p a s b) (q a s b)) n w ^ 2) =
      (1+var a s b)^n-1-(n:ℝ)*var a s b :=
  remainder_squared _ _ (sum_q ..) (centered _ _ _ hq) _ (chi_exact _ _ _ hq) n
theorem actual_orthogonality (a s b : ℝ) (hq : ∀ x, 0 < q a s b x) (n : ℕ) :
    E (q a s b) n (fun w => remn (zfun (p a s b) (q a s b)) n w *
      score (zfun (p a s b) (q a s b)) n w) = 0 :=
  rem_orthogonal _ _ (sum_q ..) (centered _ _ _ hq) _ (chi_exact _ _ _ hq) n
end
end M0031
