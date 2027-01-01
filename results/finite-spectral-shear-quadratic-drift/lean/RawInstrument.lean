import RawCarriers
import RawGrid
import RawRecord
noncomputable section
namespace RawSection
open PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC
open scoped BigOperators
def hardware (c : Mode) : Prop := c=(0,0) ∨ c=e1 ∨ c=e2
def line (l : ℤ) : Prop := l= -1 ∨ l=0 ∨ l=1
def band (l : ℤ) : Prop := l= -1 ∨ l=1
abbrev Control := {c : Mode // hardware c}
abbrev Band := {l : ℤ // line l}
abbrev Full := Fin 5 → Mode → Band → Control → ℂ
def trim (Y : Measured) : Full := fun j m l c => Y j m l.1 c.1
def refc : Control := ⟨(0,0),Or.inl rfl⟩
def c2 : Control := ⟨e2,Or.inr (Or.inr rfl)⟩
def b1 : Band := ⟨1,Or.inr (Or.inr rfl)⟩
def project (Y : Full) : Obs := fun j => unit (Y j e1 b1 c2 / Y j e1 b1 refc)
def decomp (m : Mode) (l : ℤ) (c : Mode) : Tag := by
  classical
  exact if l=0 then .inert else if m∈axes then
    if cross m c=1 then .hi else .lo else if negm m∈axes then
    if cross (negm m) c=1 then .hiConj else .loConj else .inert
def orient (m : Mode) := if m∈axes then m else negm m
def carrier (u : ℕ→ℤ) (a T : ℝ) (p : ℤ) (j : ℕ) (m c : Mode) :=
  cis (-((j:ℝ)*T*a) - (j:ℝ)*(u j:ℝ)*(2*T*p*a)*parallel (orient m) c)
def constant (m : Mode) (l : ℤ) : ℂ := if m=(0,0) ∧ l=0 then 1 else 0

/-- Crucially, the full synthetic observation uses z, *not* any hidden lift,
true metric, polynomial, or e. -/
def sectionY (u : ℕ→ℤ) (a T v η : ℝ) (p : ℤ) (z : Obs) : Full :=
  fun j m l c => mkY v (Real.arcsin (η/v)) (carrier u a T p j m c) (z j)
    (constant m l) (decomp m l c)

theorem project_section (u : ℕ→ℤ) (a T v η : ℝ) (p : ℤ) (z : Obs)
    (hv : 0<v) (hα : 0<Real.cos (Real.arcsin (η/v))) (hz : ∀ j,‖z j‖=1) :
    project (sectionY u a T v η p z)=z := by
  funext j
  have hh : decomp e1 b1.val c2.val = .hi := by norm_num [decomp,e1,e2,b1,c2,cross,axes]
  have hr : decomp e1 b1.val refc.val = .lo := by norm_num [decomp,e1,b1,refc,cross,axes]
  have ceq : carrier u a T p j e1 c2.val = carrier u a T p j e1 refc.val := by
    simp [carrier,orient,e1,e2,c2,refc,parallel,axes]
  simp only [project, sectionY, hh, hr,ceq]
  exact readback v _ hv hα _ _ _ (cis_ne _) (hz j)

/-- Full raw truth set under the actual finite-device model. Brightness and
calibration are required on *all* four designated sidebands and three hardware
controls. Every returned DFT coefficient, including dark and DC, obeys η.
The one target is the fixed (e1,+1,e2) shear, not all entries of G. -/
def RawFeasible (u : ℕ→ℤ) (T v η : ℝ) (p : ℤ) (Y : Full) (x : ℝ) : Prop :=
  ∃ (A : Type) (P : Device A) (D : QuadLC.Drift),
    0<P.a ∧ 0<P.a*P.d-P.b^2 ∧ P.J=3 ∧
    (∀ (j : Fin 5) (m : Mode) (l : Band) (c : Control), D.g j m l c≠0) ∧ x=2*T*(p:ℝ)*H P e1 1 e2 ∧
    (∀ m∈axes,∀ l,band l→∀ c,hardware c→ narrow P l ∧
      (∀ j≤4,bg P T j m l≠0) ∧ (∃ a b d,relLaw D m l c a b d) ∧
      bright (actualS u P D T p) m l c v) ∧
    ∀ (j : Fin 5) (m : Mode) (l : Band) (c : Control),
      ‖Y j m l c - actualS u P D T p j m l c‖≤η

def FullCan (u : ℕ→ℤ) (T v η : ℝ) (p : ℤ) (r : ℝ) :=
  ∃ F : Full→ℝ, ∀ Y x, RawFeasible u T v η p Y x → Near (F Y) x r

def expand (Y : Full) : Measured := fun j m l c => by
  classical
  exact if h : j<5 ∧ line l ∧ hardware c then Y ⟨j,h.1⟩ m ⟨l,h.2.1⟩ ⟨c,h.2.2⟩ else 0

theorem expand_at (Y : Full) (j : Fin 5) (m : Mode) (l : Band) (c : Control) :
    expand Y j m l c = Y j m l c := by simp [expand,j.isLt,l.property,c.property]

theorem full_to_reduced (u : ℕ→ℤ) (T v η : ℝ) (p : ℤ) (Y : Full) (x : ℝ)
    (he : 0≤η) (hlt : η<v) (hy : RawFeasible u T v η p Y x) :
    ∃ a b d e, Good e (2*Real.arcsin (η/v)) ∧ project Y=obsS u a b d x e := by
  obtain ⟨A,P,D,_,_,hJ,_,rfl,cal,hy⟩ := hy
  have hj : 0<P.J := by rw [hJ]; decide
  obtain ⟨hn,vis,⟨a,b,d,law⟩,br⟩ := cal e1 (by simp [e1,axes]) 1 (Or.inr rfl) e2 c2.property
  have no : noise (actualS u P D T p) (expand Y) e1 1 e2 η := by
    intro j hj4
    let j' : Fin 5 := ⟨j,by omega⟩
    change ‖expand Y j' e1 b1 c2 - _‖≤η ∧ ‖expand Y j' e1 b1 refc - _‖≤η
    rw [expand_at,expand_at]
    exact ⟨hy j' e1 b1 c2,hy j' e1 b1 refc⟩
  obtain ⟨a',b',d',e,g,eqf⟩ := schedule_reduction u P D T p e1 1 e2 hj hn vis a b d law (expand Y) v η he hlt br no
  refine ⟨a',b',d',e,g,?_⟩
  rw [←eqf]; funext j
  change unit (Y j e1 b1 c2 / Y j e1 b1 refc) =
    unit (expand Y j e1 b1 c2 / expand Y j e1 b1 refc)
  rw [expand_at,expand_at]

theorem full_can_upper (u : ℕ→ℤ) (T v η : ℝ) (p : ℤ) (r : ℝ)
    (he : 0≤η) (hlt : η<v) (hc : CanS u (2*Real.arcsin (η/v)) r) :
    FullCan u T v η p r := by
  obtain ⟨E,e⟩ := hc
  refine ⟨fun Y => E (project Y),?_⟩
  intro Y x hw
  obtain ⟨a,b,d,ε,g,h⟩ := full_to_reduced u T v η p Y x he hlt hw
  change Near (E (project Y)) x r
  rw [h]; exact e a b d x ε g
end RawSection
