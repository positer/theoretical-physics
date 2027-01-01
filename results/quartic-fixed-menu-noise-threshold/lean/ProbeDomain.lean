import Adaptive
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real
noncomputable section
open Set SACQHardware SACQTwoRead
namespace FixedMenuGap
abbrev Coeff := Fin 5 → ℝ
def valid (a : Coeff) := hw (a 0) (a 1) (a 2) (a 3) (a 4)
def pack (a : Coeff) (h : valid a) : Probe := ⟨_,_,_,_,_,h⟩
def coeff (p : Probe) : Coeff := ![p.c,p.d,p.e,p.B,p.A]
theorem coeff_valid (p : Probe) : valid (coeff p) := p.legal
@[simp] theorem pack_coeff (p : Probe) : pack (coeff p) (coeff_valid p)=p := by cases p; rfl
theorem coeff_bound {a : Coeff} (h : valid a) (i : Fin 5) : -(100:ℝ) ≤ a i ∧ a i ≤ 100 := by
  have atx (x:ℝ) (h₁ : -1≤x) (h₂:x≤1) := abs_le.mp (h x h₁ h₂)
  obtain ⟨u0,v0⟩ := atx 0 (by norm_num) (by norm_num)
  obtain ⟨u1,v1⟩ := atx 1 (by norm_num) (by norm_num)
  obtain ⟨u2,v2⟩ := atx (-1) (by norm_num) (by norm_num)
  obtain ⟨u3,v3⟩ := atx (1/2) (by norm_num) (by norm_num)
  obtain ⟨u4,v4⟩ := atx (-1/2) (by norm_num) (by norm_num)
  norm_num [q] at u0 v0 u1 v1 u2 v2 u3 v3 u4 v4
  have b0 : -(100:ℝ)≤a 0 ∧ a 0≤100 := by constructor <;> linarith only [u0,v0,u1,v1,u2,v2,u3,v3,u4,v4]
  have b1 : -(100:ℝ)≤a 1 ∧ a 1≤100 := by constructor <;> linarith only [u0,v0,u1,v1,u2,v2,u3,v3,u4,v4]
  have b2 : -(100:ℝ)≤a 2 ∧ a 2≤100 := by constructor <;> linarith only [u0,v0,u1,v1,u2,v2,u3,v3,u4,v4]
  have b3 : -(100:ℝ)≤a 3 ∧ a 3≤100 := by constructor <;> linarith only [u0,v0,u1,v1,u2,v2,u3,v3,u4,v4]
  have b4 : -(100:ℝ)≤a 4 ∧ a 4≤100 := by constructor <;> linarith only [u0,v0,u1,v1,u2,v2,u3,v3,u4,v4]
  fin_cases i <;> first | exact b0 | exact b1 | exact b2 | exact b3 | exact b4
theorem domain_closed : IsClosed {a : Coeff | valid a} := by
  have eq : {a : Coeff | valid a} = ⋂ x : Set.Icc (-1:ℝ) 1,
        {a : Coeff | |q (a 0) (a 1) (a 2) (a 3) (a 4) x| ≤ 1} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h x => h x x.property.1 x.property.2, fun h x hx hy => h ⟨x,hx,hy⟩⟩
  rw [eq]
  apply isClosed_iInter
  intro x
  apply isClosed_le _ continuous_const
  unfold q
  fun_prop
theorem domain_compact : IsCompact {a : Coeff | valid a} := by
  apply (isCompact_Icc (a:=fun _ : Fin 5 => (-100:ℝ)) (b:=fun _ => (100:ℝ))).of_isClosed_subset domain_closed
  intro a h
  exact ⟨fun i => (coeff_bound h i).1,fun i => (coeff_bound h i).2⟩
abbrev Menu := Fin 2 → Coeff
def allowed : Set Menu := {a | ∀ i, valid (a i)}
theorem menus_compact : IsCompact allowed := by
  convert isCompact_univ_pi (fun _ : Fin 2 => domain_compact) using 1
  ext a; simp [allowed, Set.mem_pi]
theorem menus_nonempty : allowed.Nonempty := by
  refine ⟨fun _ _ => 0, ?_⟩
  intro i x xl xu
  norm_num [q]
def asMenu (a : Menu) (h : a∈allowed) (i : Fin 2) : Probe := pack _ (h i)
def fromMenu (P : Fin 2 → Probe) : Menu := fun i => coeff (P i)
theorem fromMenu_mem (P : Fin 2 → Probe) : fromMenu P ∈ allowed := fun i => coeff_valid (P i)
theorem menu_retraction (P : Fin 2 → Probe) : asMenu _ (fromMenu_mem P)=P := by
  funext i; exact pack_coeff _
#print axioms coeff_bound
#print axioms domain_compact
#print axioms menus_compact
#print axioms menu_retraction
end FixedMenuGap
