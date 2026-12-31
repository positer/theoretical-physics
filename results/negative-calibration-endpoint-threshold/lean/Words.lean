import Actual
import Mathlib.Data.Nat.Choose.Basic
namespace UniformTag
open M0031
noncomputable section
open scoped BigOperators
abbrev W (n : ℕ) := Word Obs n
def sumW (n : ℕ) (f : W n → ℝ) := E (fun _ => 1) n f
theorem sum_succ (n : ℕ) (f : W (n+1) → ℝ) :
    sumW (n+1) f = ∑ x : Obs, sumW n (fun v => f (x,v)) := by simp [sumW,E,mean]
theorem sum_mono {n : ℕ} (f g : W n → ℝ) (h : ∀ w, f w ≤ g w) :
    sumW n f ≤ sumW n g := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    rw [sum_succ,sum_succ]; exact Finset.sum_le_sum fun i _ => ih _ _ (fun w => h (i,w))
def weight (d : Obs → ℝ) : (n : ℕ) → W n → ℝ
| 0, _ => 1
| n+1, (x,v) => d x * weight d n v
theorem sum_zero (t : ℕ) : sumW t (fun _ => 0) = 0 := by
  unfold sumW;simpa only [zero_mul] using E_scale (fun (_ : Obs)=>1) t 0 (fun _=>0)
theorem sum_scale (n : ℕ) (a : ℝ) (f : W n → ℝ) :
    sumW n (fun w => a*f w)=a*sumW n f := E_scale _ _ _ _
theorem sum_add (n : ℕ) (f g : W n → ℝ) :
    sumW n (fun w => f w+g w)=sumW n f+sumW n g := E_add _ _ _ _
theorem weighted_sum (d : Obs → ℝ) (n : ℕ) (f : W n → ℝ) :
    sumW n (fun v => weight d n v * f v) = E d n f := by
  induction n with
  | zero => simp [sumW,E,weight]
  | succ n ih =>
    rw [sum_succ]; change _ = ∑ x : Obs, d x * E d n (fun v => f (x,v))
    apply Finset.sum_congr rfl;intro x _
    simp only [weight,mul_assoc,sum_scale,ih]
theorem weight_sum (d : Obs → ℝ) (hd : ∑ x, d x = 1) (n : ℕ) :
    sumW n (weight d n) = 1 := by
  simpa using (weighted_sum d n (fun _ => 1)).trans (E_const d hd n 1)
-- All of a record's flagged cells, in the original order. Even forbidden cells survive.
def marks : (n : ℕ) → W n → List Cell
| 0, _ => []
| n+1,(x,v) => if x.1 then x.2 :: marks n v else marks n v
theorem marks_le (n : ℕ) (v : W n) : (marks n v).length ≤ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨⟨b,i⟩,v⟩:=v; cases b <;> simp [marks] <;> have:=ih v <;> omega
theorem weight_marks (d : Obs → ℝ) (b : ℝ) (hd : ∀ c, d (false,c) = b)
    (n : ℕ) (v : W n) :
    weight d n v = b^(n-(marks n v).length) * ((marks n v).map (fun c=>d (true,c))).prod := by
  induction n with
  | zero => simp [marks,weight]
  | succ n ih =>
    obtain ⟨⟨z,c⟩,v⟩:=v;have h:=marks_le n v
    cases z
    · simp only [weight,hd,ih,marks,Bool.false_eq_true,ite_false]
      rw [show n+1-(marks n v).length=(n-(marks n v).length)+1 by omega,pow_succ]; ring
    · simp [weight,ih,marks];ring
def markNumber (n : ℕ) (L : List Cell) :=
  sumW n (fun w => if marks n w = L then 1 else 0)
theorem num_nil (n : ℕ) : markNumber n [] = (4:ℝ)^n := by
  induction n with
  | zero => norm_num [markNumber,sumW,E,marks]
  | succ n ih =>
    unfold markNumber at ih ⊢
    simp [sum_succ,Fintype.sum_prod_type,marks,sum_zero,ih,pow_succ];ring
theorem num_succ_cons (n : ℕ) (a : Cell) (L : List Cell) :
    markNumber (n+1) (a::L)=4*markNumber n (a::L)+markNumber n L := by
  obtain ⟨i,j⟩:=a;cases i <;> cases j <;>
    (simp [markNumber,sum_succ,Fintype.sum_prod_type,marks,sum_zero];ring)
theorem num_eq (n : ℕ) (L : List Cell) :
    markNumber n L = (n.choose L.length : ℝ)*4^(n-L.length) := by
  induction n generalizing L with
  | zero => cases L <;> simp [markNumber,sumW,E,marks]
  | succ n ih =>
    cases L with
    | nil => simp [num_nil]
    | cons a L =>
      rw [num_succ_cons,ih,ih]
      simp only [List.length_cons,Nat.choose_succ_succ,Nat.cast_add,Nat.add_sub_add_right]
      by_cases h : L.length+1≤n
      · rw [show n-L.length=(n-(L.length+1))+1 by omega,pow_succ];ring
      · rw [Nat.choose_eq_zero_of_lt (by omega : n<L.length+1)]
        simp
end
end UniformTag
