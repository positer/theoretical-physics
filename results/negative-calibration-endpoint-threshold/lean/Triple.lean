import Words
namespace UniformTag
open M0031
noncomputable section
open scoped BigOperators
abbrev x : Cell := (false,true)
abbrev y : Cell := (true,false)
abbrev z : Cell := (true,true)
def patterns : Finset (List Cell) := {
  [z,x,x],[z,x,y],[z,y,x],[z,y,y], [x,z,x],[x,z,y],[y,z,x],[y,z,y],
  [x,x,z],[x,y,z],[y,x,z],[y,y,z]}
theorem patterns_card : patterns.card = 12 := by decide
theorem patterns_length : ∀ L ∈ patterns, L.length=3 := by decide
def hit (n : ℕ) (v : W n) := marks n v ∈ patterns
instance (n : ℕ) (v : W n) : Decidable (hit n v) := inferInstanceAs (Decidable (_ ∈ patterns))
theorem sum_interchange {α : Type} (S : Finset α) (n : ℕ) (f : W n → α → ℝ) :
    sumW n (fun w=> ∑ i ∈ S, f w i) = ∑ i ∈ S, sumW n (fun w => f w i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sum_zero]
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha,sum_add,ih]
theorem event_count (n : ℕ) :
    sumW n (fun v => if hit n v then 1 else 0) = 12*(n.choose 3 : ℝ)*4^(n-3) := by
  have h (w : W n) : (if hit n w then (1:ℝ) else 0) =
      ∑ L ∈ patterns, if marks n w=L then 1 else 0 := by by_cases h : marks n w ∈ patterns <;> simp [hit,h]
  simp_rw [h]; rw [sum_interchange]
  calc (∑ L ∈ patterns, sumW n (fun v => if marks n v = L then 1 else 0))
      = ∑ L ∈ patterns, (n.choose 3 : ℝ)*4^(n-3) := by
        apply Finset.sum_congr rfl;intro L hl;rw [←markNumber,num_eq,patterns_length _ hl]
    _ = _ := by simp [patterns_card];ring
def law (D : Cell → ℝ) (n : ℕ) (l : ℝ) := joint (1/(n:ℝ)) 1 (l/((n:ℝ)-1)) D
def back (n : ℕ) (l : ℝ) := (1-(1+l)/(n:ℝ))/4
theorem law_entry (D : Cell → ℝ) {n : ℕ} (hn : 3 ≤ n) (l : ℝ) (c : Cell) :
    law D n l (false,c)=back n l ∧ law D n l (true,c)=(D c+l/4)/(n:ℝ) := by
  have H : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (n:ℝ)≠0 := by linarith
  have h1 : (n:ℝ)-1≠0 := by linarith
  simp [law,joint,flag,back];constructor <;> field_simp <;> ring
def atom (n : ℕ) (l i j : ℝ) := back n l^(n-3) *
  (((i+12*l)/(48*(n:ℝ)))^2 * ((j+12*l)/(48*(n:ℝ))))
theorem atom_general (D : Cell → ℝ) (n : ℕ) (hn : 3≤n) (l i j : ℝ)
    (hx : D x=i/48) (hy : D y=i/48) (hz : D z=j/48) (v : W n) (hv : hit n v) :
    weight (law D n l) n v = atom n l i j := by
  rw [weight_marks _ _ (fun c => (law_entry D hn l c).1)]
  have g (L) (h : L ∈ patterns) :
      (L.map (fun c => law D n l (true,c))).prod =
      ((i+12*l)/(48*(n:ℝ)))^2 * ((j+12*l)/(48*(n:ℝ))) := by
    simp only [patterns,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> subst L <;>
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
        (law_entry D hn l _).2,hx,hy,hz] <;> ring
  rw [g _ hv,patterns_length _ hv];rfl
theorem atomP (n : ℕ) (hn : 3≤n) (l : ℝ) (v : W n) (h : hit n v) :
    weight (law P n l) n v=atom n l 9 3 := atom_general P n hn l 9 3 rfl rfl rfl v h
theorem atomQ (n : ℕ) (hn : 3≤n) (l : ℝ) (v : W n) (h : hit n v) :
    weight (law Q n l) n v=atom n l 8 4 := atom_general Q n hn l 8 4 rfl rfl rfl v h
def cfac (n : ℕ) (l : ℝ) := back n l^(n-3)/(48*(n:ℝ))^3
theorem atom_diff (n : ℕ) (l : ℝ) : atom n l 9 3 - atom n l 8 4 =
    cfac n l * ((12*l)^2+7*(12*l)-13) := by unfold atom cfac;ring
theorem cfac_pos (n : ℕ) (hn : 3 ≤ n) {l : ℝ} (hl : l ≤ 1/3) :
    0 < cfac n l := by
  have H : (3:ℝ) ≤ n := by exact_mod_cast hn
  have Hn : (0:ℝ) < n := by linarith
  have Hb : 0<back n l := by
    unfold back;have h : (1+l)/(n:ℝ)<1 := (div_lt_one Hn).2 (by linarith)
    positivity [sub_pos.mpr h]
  unfold cfac;positivity
end
end UniformTag
