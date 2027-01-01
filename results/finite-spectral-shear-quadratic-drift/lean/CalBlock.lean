import CalPhaseBand
import TwirlStates
noncomputable section
namespace CalShear
open PhaseLC RetainedLC
open scoped BigOperators
abbrev Blocks := Bool × Bool × Fin 5
abbrev Label := Blocks × Bool
def emb (q : Blocks→Mode) : Label ↪ Basis Label where
 toFun x := (x,if x.2 then q x.1 else (0,0))
 inj' _ _ eq := congrArg Prod.fst eq
@[simp] theorem emb_at (q : Blocks→Mode) (x : Label) : emb q x = (x,if x.2 then q x.1 else (0,0)) := rfl
def supp (q : Blocks→Mode) : Finset (Basis Label) := Finset.univ.map (emb q)
def block (a : ℂ) (i j : Bool) : ℂ :=
 match i,j with
 | false,false => 1
 | true,true => 1
 | true,false => a
 | false,true => star a
def kernel (c : Blocks→ℂ) (x y : Basis Label) : ℂ :=
  (if x.1.1 = y.1.1 then block (c x.1.1) x.1.2 y.1.2 else 0) / 40

theorem block_herm (a : ℂ) (i j : Bool) : block a i j = star (block a j i) := by
  cases i <;> cases j <;> simp [block]
theorem block_quad (c x y : ℂ) (hc : ‖c‖≤1) :
  0≤(star x*1*x + star x*star c*y + (star y*c*x+star y*1*y)).re := by
  let z := star y*c*x
  have hz : star x*star c*y=star z := by simp [z,mul_comm,mul_left_comm]
  have hx : star x*x=((‖x‖^2:ℝ):ℂ) := by simpa only [mul_comm,Complex.star_def,Complex.ofReal_pow] using Complex.mul_conj' x
  have hy : star y*y=((‖y‖^2:ℝ):ℂ) := by simpa only [mul_comm,Complex.star_def,Complex.ofReal_pow] using Complex.mul_conj' y
  have h1 : ‖z‖≤‖y‖*‖x‖ := by
    change ‖star y * c * x‖ ≤ _; simp only [norm_mul,norm_star]
    exact mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left hc (norm_nonneg y)) (norm_nonneg x)
  have hf := (abs_le.mp (Complex.abs_re_le_norm z)).1
  change 0≤(star x*1*x+star x*star c*y + (z+star y*1*y)).re
  rw [hz,mul_one,mul_one,hx,hy]; simp only [Complex.add_re,Complex.star_def,Complex.conj_re,Complex.ofReal_re]
  nlinarith [sq_nonneg (‖x‖-‖y‖)]

theorem blocksum {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ι→Bool→ι→Bool→ℂ)
    (h : ∀ i a j b, i≠j → F i a j b=0) :
  (∑ x : ι×Bool, ∑ y : ι×Bool, F x.1 x.2 y.1 y.2) =
   ∑ i, (F i false i false+ F i false i true + (F i true i false+F i true i true)) := by
  have dia (i : ι) (a : Bool) :
    (∑ y : ι×Bool, F i a y.1 y.2) = F i a i false+F i a i true := by
    rw [Fintype.sum_prod_type,Finset.sum_eq_single i]
    · simp [Fintype.sum_bool,add_comm]
    · intro j _ hj; simp [h i a j _ (Ne.symm hj)]
    · simp
  rw [Fintype.sum_prod_type]
  simp only [dia,Fintype.sum_bool]
  apply Finset.sum_congr rfl; intro i _; ring

def blockState (q : Blocks→Mode) (c : Blocks→ℂ) (hc : ∀ i, ‖c i‖≤1) : State (supp q) where
 entry := kernel c
 herm := by
  rintro ⟨⟨i,b⟩,x⟩ _ ⟨⟨j,d⟩,y⟩ _
  by_cases h : i=j
  · subst j; simp [kernel,block_herm (c i) d b]
  · simp [kernel,h,Ne.symm h]
 trace_one := by
  simp only [supp,Finset.sum_map,emb,Function.Embedding.coeFn_mk,kernel,if_true]
  change ∑ x : Blocks × Bool, block (c x.1) x.2 x.2 / 40 = 1
  have hb (x : Label) : block (c x.1) x.2 x.2 = 1 := by cases x.2 <;> rfl
  simp [hb,Label,Blocks]
 positive := by
  intro f
  simp only [supp,Finset.sum_map]
  let F := fun (i : Blocks) (b : Bool) => f (emb q (i,b))
  have id : (∑ x : Label, ∑ y : Label, star (f (emb q x))*kernel c (emb q x) (emb q y)*f (emb q y)) =
   (∑ i : Blocks, (star (F i false)*1*(F i false)+star (F i false)*star (c i)*(F i true)+
      (star (F i true)*(c i)*(F i false)+star (F i true)*1*(F i true))))*(1/40:ℝ) := by
    let Z := fun (i : Blocks) (a : Bool) (j : Blocks) (b : Bool) =>
      star (F i a)*kernel c (emb q (i,a)) (emb q (j,b))*F j b
    change (∑ x : Blocks×Bool, ∑ y : Blocks×Bool, Z x.1 x.2 y.1 y.2) = _
    rw [blocksum Z (by intro i a j b hij; simp [Z,kernel,hij])]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    simp [Z,kernel,block]; ring
  rw [id,Complex.re_mul_ofReal,Complex.re_sum]
  exact mul_nonneg (Finset.sum_nonneg (fun i _ => block_quad _ _ _ (hc i))) (by positivity)
end CalShear
