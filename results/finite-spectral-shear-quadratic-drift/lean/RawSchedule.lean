import RawPhysicalUpper
import RawCircle
noncomputable section
namespace RawSection
open PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC
variable {A : Type*}
def actualS (u : ℕ→ℤ) (P : Device A) (D : QuadLC.Drift) (T : ℝ) (p : ℤ) : Measured :=
  fun j => measure P D T (sign j*u j*p) j
def obsS (u : ℕ→ℤ) (a b d x : ℝ) (e : ℕ→ℝ) : Obs :=
  fun j => cis (pol a b d j-enc u x j+e j)
def CanS (u : ℕ→ℤ) (ρ r : ℝ) :=
  ∃ E : Obs→ℝ, ∀ a b d x e, Good e ρ → Near (E (obsS u a b d x e)) x r

theorem same_codes (n : Bool) (ρ r : ℝ) : CanS (code n) ρ r ↔ Can n ρ r := Iff.rfl

theorem schedule_true (u : ℕ→ℤ) (P : Device A) (D : QuadLC.Drift) (T : ℝ) (p : ℤ)
    (j : ℕ) (hj4 : j≤4) (m : Mode) (l : ℤ) (c : Mode) (hj : 0<P.J) (hn : narrow P l)
    (vis : bg P T j m l≠0) (a b d : ℝ) (law : relLaw D m l c a b d) :
    R (actualS u P D T p) m l c j = cis (pol (a+deltaPhase D.o D.α m l c)
      (b+deltaPhase D.v D.ω m l c) (d+deltaPhase D.acc D.β m l c) j -
      enc u (2*T*(p:ℝ)*H P m l c) j) := by
  have ee : R (actualS u P D T p) m l c j = R (measure P D T (sign j*u j*p)) m l c j := by simp only [R,rat,actualS]
  rw [ee,device_phase P D T (sign j*u j*p) j hj4 m l c hj hn vis a b d law]
  congr 1; simp only [enc,traj,Int.cast_mul,sign]; split <;> push_cast <;> ring

theorem schedule_reduction (u : ℕ→ℤ) (P : Device A) (D : QuadLC.Drift) (T : ℝ) (p : ℤ)
    (m : Mode) (l : ℤ) (c : Mode) (hj : 0<P.J) (hn : narrow P l)
    (vis : ∀ j≤4,bg P T j m l≠0) (a b d : ℝ) (law : relLaw D m l c a b d)
    (Y : Measured) (v η : ℝ) (he : 0≤η) (hlt : η<v)
    (br : bright (actualS u P D T p) m l c v) (no : noise (actualS u P D T p) Y m l c η) :
    ∃ A₀ A₁ A₂ e, Good e (2*Real.arcsin (η/v)) ∧
    (fun j : Fin 5 => R Y m l c j) = obsS u A₀ A₁ A₂ (2*T*(p:ℝ)*H P m l c) e := by
  obtain ⟨e,E⟩ := shared_lifts _ Y m l c v η he hlt br no
  refine ⟨a+deltaPhase D.o D.α m l c,b+deltaPhase D.v D.ω m l c,
    d+deltaPhase D.acc D.β m l c,e,fun j h => (E j h).1,?_⟩
  funext j
  have h : (j:ℕ)≤4 := by omega
  rw [(E j h).2,schedule_true u P D T p j h m l c hj hn (vis j h) a b d law,←cis_add]
  rfl
end RawSection
