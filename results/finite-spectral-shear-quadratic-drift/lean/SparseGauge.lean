import CalAuthorModel
import Cal40Factor
import SparseInterp
noncomputable section
namespace Sparse
open CalShear PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC RawSection
open scoped BigOperators
abbrev Locks := Bool → Bool → Fin 5 → Prop
def Locked (L : Locks) (c : Blocks→ℂ) := ∀ x w j, L x w j → ∃ A:ℝ, 1≤A ∧ sval c x w j=(A:ℂ)
def World (L : Locks) (u : ℕ→ℤ) (g T v η : ℝ) (p : ℤ) (exactDC : Bool) (Y : Full) (y : ℝ) :=
 ∃ (h : Disp) (c : Blocks→ℂ) (hc : ∀ b,‖c b‖≤1) (D : QuadLC.Drift),
 known40 D v ∧ y=2*T*(p:ℝ)*g*h.1 ∧ sourceOK c Real.pi ∧ Locked L c ∧ (exactDC=true → dcExact Y v) ∧
 ∀ (j : Fin 5) (m : Mode) (l : Band) (a : Control),
  ‖Y j m l a - actualS u (blockDevice c hc g T h) D T p j m l a‖≤η
def Ach (L : Locks) (u : ℕ→ℤ) (g T v η : ℝ) (p : ℤ) (exactDC : Bool) (r : ℝ) :=
 ∃ F : Full→ℝ, ∀ Y y, World L u g T v η p exactDC Y y → Near (F Y) y r
def shift (D : QuadLC.Drift) (A B C : ℝ) : QuadLC.Drift :=
 { D with α:=fun c=>D.α c-A, ω:=fun c=>D.ω c-B, β:=fun c=>D.β c-C }
theorem shifted_truth (u : ℕ→ℤ) (φ : ℕ→ℝ) (g T v k a b d A B C : ℝ) (p : ℤ)
  (j : ℕ) (hj : j<5) (hT : 0<T) (m c : Mode) (l : ℤ) (hl : line l) (hc : hardware c) :
 actualS u (whole (fun n=>φ n-pol A B C n) g T (k,k)) (shift (D40 T g k v a b d) A B C) T p j m l c =
 C40 u g T v p j m l c * cis ((l:ℝ)*φ j+
    (if c=(0,0) then 0 else -(l:ℝ)*(pol a b d j-enc u (2*T*(p:ℝ)*g*k) j))) := by
  rw [actualS,QuadLC.physical_factor (whole (fun n=>φ n-pol A B C n) g T (k,k)) (shift (D40 T g k v a b d) A B C) T (sign j*u j*p) j m l c (by change (0:ℕ)<3; decide) (narrowB _ _ _ _ _ hl),
    diag40 _ _ _ _ _ hj hT _ _ hl,whole_hrow,origin_polynomial]
  unfold C40
  change _ * cis _ * (40*v:ℝ) * cis _ = _
  rw [show ∀ (x y z : ℂ), x*y*(40*v:ℝ)*z=(x*(40*v:ℝ))*(y*z) by intros; ring]
  simp only [mul_assoc,←cis_add]
  congr 3
  rcases hc with rfl|rfl|rfl <;>
    rcases (show sign j=1 ∨ sign j= -1 by unfold sign; split <;> simp) with hs|hs <;>
    simp [hs,shift,D40,drift,originPhase,dotDisp,pol,enc,e1,e2] <;> ring


theorem cfun_pi (f : ℕ→ℝ) : sourceOK (cfun f) Real.pi := by
 intro x w j
 let t := (sgn w:ℝ)*f j
 refine ⟨1,(cis t).arg,le_rfl,Complex.abs_arg_le_pi _,?_⟩
 rw [cfun_sval,arg_cis_unbounded]; simp [t]
end Sparse
