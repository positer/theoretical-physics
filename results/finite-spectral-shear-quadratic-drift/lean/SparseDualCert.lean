import SparseCert
noncomputable section
namespace Sparse
open PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC
def vv {R : Type*} (a b c d e:R) (j:Fin 5) := match j.val with
 | 0=>a | 1=>b | 2=>c | 3=>d | _=>e
structure Dual where
 A : Fin 5→ℤ
 R : Fin 5→ℤ
 half : ℤ
def dual (n:Bool) (m:Fin 5) : Dual :=
 let z:Fin 5→ℤ:=fun _=>0
 match n,m.val with
 | false,0 | false,1 => ⟨vv (-3) 8 (-6) 0 1, vv 3 (-8) 6 0 (-1),8⟩
 | false,2 => ⟨vv (-1) 2 0 (-2) 1,z,2⟩
 | false,3 => ⟨vv (-3) 8 (-6) 0 1,z,8⟩
 | false,_ => ⟨vv (-1) 3 (-3) 1 0,z,3⟩
 | true,0 => ⟨vv 0 (-1) 3 (-3) 1,z,5⟩
 | true,1 => ⟨vv (-1) 0 6 (-8) 3,z,12⟩
 | true,2 => ⟨vv (-1) 0 6 (-8) 3,vv 0 2 (-6) 6 (-2),12⟩
 | true,3 => ⟨vv 0 (-8) 24 (-24) 8,vv 3 0 (-18) 24 (-9),40⟩
 | true,_ => ⟨vv 1 (-3) 3 (-1) 0,z,3⟩
def slope (w:Dual) : ℝ:=2*(w.half:ℝ)
def dot5 {R : Type*} [Ring R] (w:Fin 5→ℤ) (z:Fin 5→R) :=
 ((w 0:R)*z 0)+((w 1:R)*z 1)+((w 2:R)*z 2)+((w 3:R)*z 3)+((w 4:R)*z 4)
def l1 (w:Fin 5→ℤ) : ℝ:=|(w 0:ℝ)|+|(w 1:ℝ)|+|(w 2:ℝ)|+|(w 3:ℝ)|+|(w 4:ℝ)|
def total (w:Dual):ℝ:=l1 w.A+l1 w.R

theorem dual_bound (n : Bool) (m : Fin 5) :
 let w:=dual n m
 let c:=cert n m
 0<slope w ∧ w.A m+w.R m=0 ∧ total w/(slope w)=c.y /c.D ∧
 slope w*(amp n 2)+total w≤400 := by
 cases n <;> fin_cases m <;> norm_num [dual,vv,total,l1,slope,cert,amp]

theorem dual_ann (n:Bool) (m:Fin 5) (a b d A B C y :ℝ) :
 let w:=dual n m
 dot5 w.A (fun j=>pol a b d j)+dot5 w.R (fun j=>pol A B C j)=0 ∧
 dot5 w.A (fun j=>enc (code n) y j)=slope w*y := by
 cases n <;> fin_cases m <;> norm_num [dual,vv,dot5,pol,enc,SwitchLC.code,slope] <;> constructor <;> ring

theorem dot5_bound (w:Fin 5→ℤ) (e:Fin 5→ℝ) (α:ℝ) (he:∀j,|e j|≤α) : |dot5 w e|≤l1 w*α := by
 have H (j:Fin 5) : |(w j:ℝ)*e j|≤|(w j:ℝ)| *α := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (he j) (abs_nonneg _)
 have point(j:Fin 5): -(|(w j:ℝ)| *α)≤(w j:ℝ)*e j ∧ (w j:ℝ)*e j≤|(w j:ℝ)| *α:=abs_le.mp (H j)
 unfold dot5 l1; apply abs_le.mpr; constructor
 · linarith only [(point 0).1,(point 1).1,(point 2).1,(point 3).1,(point 4).1]
 · linarith only [(point 0).2,(point 1).2,(point 2).2,(point 3).2,(point 4).2]

theorem erase_source (w:Dual) (m:Fin 5) (s:Fin 5→ℝ) (h:w.A m+w.R m=0) (hz:∀j,j≠m→s j=0) :
 dot5 w.A s+dot5 w.R s=0 := by
 have H (j:Fin 5) : (w.A j:ℝ)*s j+(w.R j:ℝ)*s j=0 := by
   by_cases hj:j=m
   · subst j; rw [←add_mul,←Int.cast_add,h]; simp
   · rw [hz j hj]; ring
 unfold dot5
 linarith only [H 0,H 1,H 2,H 3,H 4]

theorem alias_refine (h:ℤ) (N X y W τ α base:ℝ) (t:ℤ) (pos : 0<2*(h:ℝ))
 (ht:|τ|≤N*α) (hW:W=2*(h:ℝ)*y+τ+t*(2*Real.pi)) (hc:Near X y base)
 (small : (2*(h:ℝ))*base+N*α<Real.pi) :
 Near (X-pr ((2*(h:ℝ))*X-W)/(2*(h:ℝ))) y ((N/(2*(h:ℝ)))*α) := by
 let L:=2*(h:ℝ)
 have hpos:0<L:=pos
 obtain ⟨k,hk⟩:=hc
 let x:=L*(X-y-k*Real.pi)-τ
 have hx:|x|<Real.pi:=by
   have addb:=abs_add_le (L*(X-y-k*Real.pi)) (-τ)
   rw [abs_neg] at addb
   calc |x| ≤ |L*(X-y-k*Real.pi)|+|τ| := addb
        _ = L*|X-y-k*Real.pi|+|τ|:=by rw [abs_mul,abs_of_pos hpos]
        _ ≤ L*base+N*α:=add_le_add (mul_le_mul_of_nonneg_left hk hpos.le) ht
        _ < Real.pi:=small
 have id: L*X-W=x+((h*k-t:ℤ):ℝ)*(2*Real.pi):=by rw [hW]; dsimp [x,L]; push_cast; ring
 refine ⟨k,?_⟩
 change |X-pr (L*X-W)/L-y-k*Real.pi|≤N/L*α
 rw [id,pr_shift,principal_small hx]
 rw [show X-x/L-y-k*Real.pi=τ/L by dsimp [x]; field_simp; ring,abs_div,abs_of_pos hpos,
     show N/L*α=N*α/L by ring]
 exact div_le_div_of_nonneg_right ht hpos.le
#print axioms dual_bound
#print axioms dual_ann
#print axioms dot5_bound
#print axioms erase_source
#print axioms alias_refine
end Sparse
