import CalWholeGap
import CalShearRecord
import Cal40Upper
noncomputable section
namespace CalShear
open PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC RawSection
open scoped BigOperators

def C40 (u : ℕ→ℤ) (g T v : ℝ) (p : ℤ) (j : ℕ) (m : Mode) (l : ℤ) (c : Mode) : ℂ :=
  base40 ((j:ℝ)*T*g) m l * (40*v:ℝ) * cis (-enc u (2*T*(p:ℝ)*g*parallel m c) j)

theorem whole_hrow (φ : ℕ→ℝ) (g T : ℝ) (h : Disp) (m c : Mode) (l : ℤ) :
  H (whole φ g T h) m l c = g*parallel m c - (l:ℝ)*g*((c.1:ℝ)*h.1+(c.2:ℝ)*h.2) := by
  change H (dev g h) m l c=_; exact hrow _ _ _ _ _

/-- Fully physical block spectra for reference and boost; after the known
carrier, unknown common source phase and active shear are cleanly separated. -/
theorem whole_diag_truth (u : ℕ→ℤ) (φ : ℕ→ℝ) (g T v k a b d : ℝ) (p : ℤ)
  (j : ℕ) (hj : j<5) (hT : 0<T) (m c : Mode) (l : ℤ) (hl : line l) (hc : hardware c) :
 actualS u (whole φ g T (k,k)) (D40 T g k v a b d) T p j m l c =
 C40 u g T v p j m l c * cis ((l:ℝ)*φ j+
    (if c=(0,0) then 0 else -(l:ℝ)*(pol a b d j-enc u (2*T*(p:ℝ)*g*k) j))) := by
  rw [actualS,QuadLC.physical_factor (whole φ g T (k,k)) (D40 T g k v a b d) T (sign j*u j*p) j m l c (by change (0:ℕ)<3; decide) (narrowB _ _ _ _ _ hl),
    diag40 _ _ _ _ _ hj hT _ _ hl,whole_hrow,origin_polynomial]
  unfold C40
  change _ * cis _ * (40*v:ℝ) * cis _ = _
  rw [show ∀ (x y z : ℂ), x*y*(40*v:ℝ)*z=(x*(40*v:ℝ))*(y*z) by intros; ring]
  simp only [mul_assoc,←cis_add]
  congr 3
  rcases hc with rfl|rfl|rfl <;>
    rcases (show sign j=1 ∨ sign j= -1 by unfold sign; split <;> simp) with hs|hs <;>
    simp [hs,D40,drift,originPhase,dotDisp,pol,enc,e1,e2] <;> ring

theorem C40_bound (u : ℕ→ℤ) (g T v : ℝ) (p : ℤ) (j : ℕ) (m : Mode) (l : ℤ)
   (hl : l≠0) (c : Mode) (hv : 0≤v) : ‖C40 u g T v p j m l c‖≤v := by
  have h : C40 u g T v p j m l c=C u g T v p j m l c := by
    simp only [C40,base40,if_neg hl,C,Complex.ofReal_mul]
    push_cast; ring
  rw [h]; exact C_bound _ _ _ _ _ _ _ _ hl _ hv
end CalShear
