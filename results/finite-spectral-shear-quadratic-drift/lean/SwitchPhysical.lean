import SwitchModel
noncomputable section
namespace SwitchLC
open QuadLC PhaseLC RetainedLC SignedLC ClockLC PulseLC
variable {A : Type*}
/-- At frame j the previous native hardware is given the indicated signed boost;
the old encoder multiplies its argument by sign j, cancelling the extra sign j. -/
def actual (n : Bool) (P : Device A) (D : QuadLC.Drift) (T : ℝ) (p : ℤ) : Measured :=
  fun j => measure P D T (sign j * code n j * p) j

theorem true_phase (n : Bool) (P : Device A) (D : QuadLC.Drift) (T : ℝ) (p : ℤ)
    (j : ℕ) (hj4 : j≤4) (m : Mode) (l : ℤ) (c : Mode) (hj : 0<P.J) (hn : narrow P l)
    (vis : bg P T j m l ≠ 0) (a b d : ℝ) (law : relLaw D m l c a b d) :
    R (actual n P D T p) m l c j =
    cis (phase n (a+deltaPhase D.o D.α m l c) (b+deltaPhase D.v D.ω m l c)
      (d+deltaPhase D.acc D.β m l c) (2*T*(p:ℝ)*H P m l c) j) := by
  have eqZ : R (actual n P D T p) m l c j = R (measure P D T (sign j * code n j * p)) m l c j := by simp only [R,rat,actual]
  rw [eqZ]
  rw [device_phase P D T (sign j * code n j * p) j hj4 m l c hj hn vis a b d law]
  congr 1; simp only [phase,enc,traj,Int.cast_mul,sign]; split <;> push_cast <;> ring

def wrap (u : ℝ) := pr (2*u)/2
theorem unwrap {u x r κ : ℝ} (near : Near u x r)
    (prior : |x|≤Real.pi/2-κ) (gate : r<κ) : |wrap u-x|≤r := by
  obtain ⟨k,hk⟩ := near
  let z := u-x-k*Real.pi
  have hz : |z|≤r := hk
  have hq : |2*(x+z)|<Real.pi := by
    obtain ⟨xl,xu⟩ := abs_le.mp prior
    obtain ⟨zl,zu⟩ := abs_le.mp hz
    apply abs_lt.mpr; constructor <;> linarith
  unfold wrap
  rw [show 2*u=2*(x+z)+k*(2*Real.pi) by dsimp [z]; ring,pr_shift,principal_small hq,
    show 2*(x+z)/2-x=z by ring]; exact hz

def cost (n : Bool) (ρ : ℝ) := if n then 3*ρ/4 else 9*ρ/8
def dec (n : Bool) (z : Obs) := if n then newD z else oldD z
def read (n : Bool) (Y : Measured) (T : ℝ) (p : ℤ) (m : Mode) (l : ℤ) (c : Mode) :=
  wrap (dec n (fun j => R Y m l c j)) / (2*T*(p:ℝ))

theorem measured (n : Bool) (P : Device A) (D : QuadLC.Drift) (T : ℝ) (ht : 0<T) (p : ℤ)
    (hp : 0<p) (m : Mode) (l : ℤ) (c : Mode) (hj : 0<P.J) (hn : narrow P l)
    (vis : ∀ j≤4, bg P T j m l ≠ 0) (a b d : ℝ) (law : relLaw D m l c a b d)
    (Y : Measured) (v η κ : ℝ) (he : 0≤η) (hlt : η<v)
    (br : bright (actual n P D T p) m l c v) (no : noise (actual n P D T p) Y m l c η)
    (ρ : ℝ) (hrho : ρ=2*Real.arcsin (η/v))
    (safe : (if n then 30 else 18)*ρ<Real.pi)
    (prior : |2*T*(p:ℝ)*H P m l c|≤Real.pi/2-κ) (gate : cost n ρ<κ) :
    |read n Y T p m l c - H P m l c| ≤ cost n ρ/(2*T*(p:ℝ)) := by
  obtain ⟨e,E⟩ := shared_lifts _ Y m l c v η he hlt br no
  have ge : Good e ρ := fun j hj4 => hrho ▸ (E j hj4).1
  let a' := a + deltaPhase D.o D.α m l c
  let b' := b + deltaPhase D.v D.ω m l c
  let d' := d + deltaPhase D.acc D.β m l c
  let x := 2*T*(p:ℝ)*H P m l c
  have eqf : (fun j : Fin 5 => R Y m l c j) = obs n a' b' d' x e := by
    funext j
    have j4 : (j:ℕ)≤4 := by omega
    rw [(E j j4).2,true_phase n P D T p j j4 m l c hj hn (vis j j4) a b d law,←cis_add]
    rfl
  have h : Near (dec n (obs n a' b' d' x e)) x (cost n ρ) := by
    cases n
    · exact old_upper _ _ _ _ _ e ge (by simpa using safe)
    · exact new_upper _ _ _ _ _ e ge (by simpa using safe)
  have rr := unwrap h prior gate
  have prp : 0<(p:ℝ) := by exact_mod_cast hp
  have den : 0<2*T*(p:ℝ) := by positivity
  rw [read,eqf, div_sub' den.ne',abs_div,abs_of_pos den, div_le_div_iff_of_pos_right den]
  exact rr

theorem physical_inverse (n : Bool) (P : Device A) (D : QuadLC.Drift) (T : ℝ) (ht : 0<T)
    (k p : ℤ) (hk : 0<k) (hp : 0<p) (hj : 0<P.J) (v η κ lam ρ : ℝ)
    (he : 0≤η) (hlt : η<v) (hrho : ρ=2*Real.arcsin (η/v)) (Y : Measured)
    (safe : (if n then 30 else 18)*ρ<Real.pi) (hκ : cost n ρ<κ)
    (prior : lower P.a P.b P.d lam) (gate : 2*(cost n ρ/(2*T*(p:ℝ)))<lam)
    (cal : axesSide k (fun m l c => narrow P l ∧ (∀ j≤4,bg P T j m l ≠ 0) ∧
      (∃ a b d,relLaw D m l c a b d) ∧ bright (actual n P D T p) m l c v ∧
      noise (actual n P D T p) Y m l c η ∧
      |2*T*(p:ℝ)*H P m l c|≤Real.pi/2-κ)) :
    closedBound P (read n Y T p) k lam (cost n ρ/(2*T*(p:ℝ))) := by
  apply geometry _ _ _ hk _ _ prior gate
  intro m hm l hl c hc
  obtain ⟨hn,vis,⟨a,b,d,law⟩,br,no,margin⟩ := cal m hm l hl c hc
  exact measured n P D T ht p hp m l c hj hn vis a b d law Y v η κ he hlt br no ρ hrho safe margin hκ
end SwitchLC
