import CalShearRecord
import CalBlockRead
import CalBandUpper
noncomputable section
namespace CalShear
open PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC RawSection
open scoped BigOperators
def known40 (D : QuadLC.Drift) (v : ℝ) := ∀ j m l c, D.g j m l c=(40*v:ℝ)
def D40 (T g k v a b d : ℝ) : QuadLC.Drift :=
 { drift T g k v a b d with g := fun _ _ _ _ => (40*v:ℝ) }
def loaded (g T : ℝ) (h : Disp) (ρ : State (supp baxis)) : Device Label := {whole (fun _=>0) g T h with ρ:=ρ}

/-- Full finite support; not restricted to the block-coherence subclass in
the lower witness. The absolute electronic gain is the same 40v on all
coordinates. Only the one measured active/reference sideband actually used
in the upper bound is required to be visible and source-phase calibrated. -/
def F40 (u : ℕ→ℤ) (g T v η δ : ℝ) (p : ℤ) (Y : Full) (y : ℝ) :=
 ∃ (h : Disp) (ρ : State (supp baxis)) (D : QuadLC.Drift), known40 D v ∧
 y=2*T*(p:ℝ)*g*h.1 ∧
 (∀ j : Fin 5, ∃ w φ : ℝ, 1/40≤w ∧ |φ|≤δ ∧
    bg (loaded g T h ρ) T j e2 (-1)=(w:ℂ)*cis (-(j:ℝ)*T*(g+g*h.2)+φ)) ∧
 ∀ (j : Fin 5) (m : Mode) (l : Band) (c : Control),
    ‖Y j m l c-actualS u (loaded g T h ρ) D T p j m l c‖≤η

def Can40 (u : ℕ→ℤ) (g T v η δ : ℝ) (p : ℤ) (r : ℝ) :=
 ∃ F : Full→ℝ, ∀ Y y, F40 u g T v η δ p Y y → Near (F Y) y r
def read40Pair (η v δ : ℝ) (Y : Full) : Obs := selectedRead (Real.arcsin (η/v)) δ
  (fun j => Y j e2 mn c1) (fun j => Y j e2 mn refc)

theorem whole_read_phys (u : ℕ→ℤ) (g T v : ℝ) (p : ℤ) (h : Disp) (ρ : State (supp baxis))
  (D : QuadLC.Drift) (gain : known40 D v) (wm bθ : Fin 5→ℝ)
  (hx : ∀ j : Fin 5, bg (loaded g T h ρ) T j e2 (-1) =
       (wm j:ℂ)*cis (-(j:ℝ)*T*(g+g*h.2)+bθ j)) (c : Mode) :
 ∃ a b d, ∀ j : Fin 5, actualS u (loaded g T h ρ) D T p j e2 (-1) c =
   ((40*v*wm j:ℝ):ℂ)*cis (pol a b d j - enc u (2*T*(p:ℝ)*H (loaded g T h ρ) e2 (-1) c) j+bθ j) := by
 let O := fun o θ => originPhase o θ e2 (-1) c
 refine ⟨O D.o D.α,O D.v D.ω-T*(g+g*h.2),O D.acc D.β,?_⟩
 intro j
 rw [actualS,QuadLC.physical_factor (loaded g T h ρ) D T (sign j*u j*p) j e2 (-1) c
     (by change (0:ℕ)<3; decide) (narrowB (fun _=>0) g T h (-1) (Or.inl rfl)),hx,gain,origin_polynomial]
 rw [show (wm j:ℂ)*cis (-(j:ℝ)*T*(g+g*h.2)+bθ j)*(40*v:ℝ) =
      ((40*v*wm j:ℝ):ℂ)*cis (-(j:ℝ)*T*(g+g*h.2)+bθ j) by push_cast; ring,
       mul_assoc,←cis_add]
 congr 2
 unfold O pol enc
 rcases (show sign j=1 ∨ sign j= -1 by unfold sign; split <;> simp) with js|js <;>
      rw [js] <;> push_cast <;> ring

theorem forty_full_to_obs (u : ℕ→ℤ) (g T v η δ : ℝ) (p : ℤ) (Y : Full) (y : ℝ)
   (he : 0≤η) (hlt : η<v) (hf : F40 u g T v η δ p Y y) :
  ∃ a b d e, Good e (Real.arcsin (η/v)+min (Real.arcsin (η/v)) δ) ∧
       read40Pair η v δ Y = obsS u a b d y e := by
 obtain ⟨h,ρ,D,gain,rfl,cal,noise⟩ := hf
 choose w ψ hw hψ hx using cal
 obtain ⟨a,b,d,active⟩ := whole_read_phys u g T v p h ρ D gain w ψ hx e1
 obtain ⟨a',b',d',ref⟩ := whole_read_phys u g T v p h ρ D gain w ψ hx (0,0)
 have hp : H (loaded g T h ρ) e2 (-1) e1 = g*h.1 := by
    change H (dev g h) e2 (-1) e1 = _
    rw [hrow]; simp [e1,e2,parallel]
 have hz : H (loaded g T h ρ) e2 (-1) (0,0)=0 := by simp [H,dotDisp]
 apply band_observed u v η δ a b d a' b' d' (2*T*(p:ℝ)*g*h.1)
     (fun j=>Y j e2 mn c1) (fun j=>Y j e2 mn refc) ψ (fun j=>40*v*w j)
 · intro j; nlinarith only [mul_nonneg (sub_nonneg.mpr (hw j)) (he.trans hlt.le)]
 · exact he
 · exact hlt
 · exact hψ
 · intro j
   have nj := noise j e2 mn c1
   change ‖Y j e2 mn c1 - actualS u (loaded g T h ρ) D T p j e2 (-1) e1‖≤η at nj
   rw [active,hp] at nj
   simpa only [mul_assoc] using nj
 · intro j
   have nj := noise j e2 mn refc
   change ‖Y j e2 mn refc - actualS u (loaded g T h ρ) D T p j e2 (-1) (0,0)‖≤η at nj
   rw [ref,hz] at nj
   simpa [enc] using nj
end CalShear
