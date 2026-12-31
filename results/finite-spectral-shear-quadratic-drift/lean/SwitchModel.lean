import QuadNearest
import QuadEndpoint
noncomputable section
namespace SwitchLC
open QuadLC PhaseLC RetainedLC SignedLC ClockLC PulseLC
abbrev Obs := Fin 5 → ℂ
def code (n : Bool) (j : ℕ) : ℤ := if j ≤ (if n then 2 else 1) then 1 else -1
def phase (n : Bool) (a b d x : ℝ) (j : ℕ) := pol a b d j - enc (code n) x j
def obs (n : Bool) (a b d x : ℝ) (e : ℕ→ℝ) : Obs :=
  fun j => cis (phase n a b d x j + e j)
def Good (e : ℕ→ℝ) (ρ : ℝ) := ∀ j≤4, |e j|≤ρ
/-- Closed circular error ball on ℝ/(πℤ); attained by a lattice representative. -/
def Near (a x r : ℝ) := ∃ k : ℤ, |a-x-k*Real.pi|≤r
def Can (n : Bool) (ρ r : ℝ) :=
  ∃ D : Obs→ℝ, ∀ a b d x e, Good e ρ → Near (D (obs n a b d x e)) x r
def ext (z : Obs) (j : ℕ) := if h : j<5 then z ⟨j,h⟩ else 1
def aa (z : Obs) := (stencil (ext z) 0).arg
def bb (z : Obs) := (stencil (ext z) 1).arg
def pr (x : ℝ) := (cis x).arg
theorem principal_lift (x : ℝ) : ∃ n : ℤ, pr x-x=n*(2*Real.pi) :=
  (period_cis _).1 ((cis_same _ _).1 (arg_cis_unbounded x))
theorem principal_small {x : ℝ} (h : |x|<Real.pi) : pr x=x :=
  arg_cis ⟨(abs_lt.mp h).1,le_of_lt (abs_lt.mp h).2⟩
theorem pr_shift (x : ℝ) (k : ℤ) : pr (x+k*(2*Real.pi))=pr x := by
  unfold pr; rw [cis_add,(period_cis _).2 ⟨k,rfl⟩,mul_one]
theorem raw_angles (n : Bool) (a b d x : ℝ) (e : ℕ→ℝ) :
    let z := obs n a b d x e
    ∃ k l : ℤ, aa z=(if n then 6 else -6)*x+delta e 0+k*(2*Real.pi) ∧
      bb z=(if n then -10 else 2)*x+delta e 1+l*(2*Real.pi) := by
  dsimp only
  let g := fun j => phase n a b d x j + e j
  have eqf (j : ℕ) (h : j≤4) : ext (obs n a b d x e) j = cis (g j) := by
    simp [ext,obs,g,show j<5 by omega]
  have eq0 := stencil_local _ _ 0 (by decide) eqf
  have eq1 := stencil_local _ _ 1 (by decide) eqf
  rw [stencil_angles] at eq0 eq1
  obtain ⟨k,hk⟩ := principal_lift (delta g 0)
  obtain ⟨l,hl⟩ := principal_lift (delta g 1)
  refine ⟨k,l,?_,?_⟩
  · rw [aa,eq0]; change pr _ = _
    rw [show pr (delta g 0)=delta g 0+k*(2*Real.pi) by linarith only [hk]]
    cases n <;> norm_num [delta,g,phase,pol,enc,code] <;> ring
  · rw [bb,eq1]; change pr _ = _
    rw [show pr (delta g 1)=delta g 1+l*(2*Real.pi) by linarith only [hl]]
    cases n <;> norm_num [delta,g,phase,pol,enc,code] <;> ring

def newD (z : Obs) := (2*aa z+bb z)/2-5*pr (5*aa z+3*bb z)/24
def oldD (z : Obs) := bb z/2-3*pr (aa z+3*bb z)/16

theorem weights {ρ : ℝ} {e : ℕ→ℝ} (g : Good e ρ) :
  |5*delta e 0+3*delta e 1|≤30*ρ ∧ |delta e 0+3*delta e 1|≤18*ρ ∧
  |3*delta e 0+delta e 1|≤18*ρ := by
  obtain ⟨a,A⟩ := abs_le.mp (g 0 (by decide))
  obtain ⟨b,B⟩ := abs_le.mp (g 1 (by decide))
  obtain ⟨c,C⟩ := abs_le.mp (g 2 (by decide))
  obtain ⟨d,D⟩ := abs_le.mp (g 3 (by decide))
  obtain ⟨h,H⟩ := abs_le.mp (g 4 (by decide))
  simp only [abs_le]; norm_num [delta]; constructor
  · constructor <;> linarith
  · constructor <;> constructor <;> linarith

theorem new_upper (a b d x ρ : ℝ) (e : ℕ→ℝ) (g : Good e ρ) (safe : 30*ρ<Real.pi) :
    Near (newD (obs true a b d x e)) x (3*ρ/4) := by
  obtain ⟨k,l,h0,h1⟩ := raw_angles true a b d x e
  simp only [ite_true] at h0 h1
  obtain ⟨w,q,_⟩ := weights g
  refine ⟨2*k+l,?_⟩
  unfold newD; rw [h0,h1]
  rw [show 5 * (6*x+delta e 0+k*(2*Real.pi))+3*(-10*x+delta e 1+l*(2*Real.pi)) =
      5*delta e 0+3*delta e 1+((5*k+3*l:ℤ):ℝ)*(2*Real.pi) by push_cast; ring,
    pr_shift, principal_small (lt_of_le_of_lt w safe)]
  obtain ⟨ql,qu⟩ := abs_le.mp q
  push_cast; apply abs_le.mpr; constructor <;> linarith
theorem old_upper (a b d x ρ : ℝ) (e : ℕ→ℝ) (g : Good e ρ) (safe : 18*ρ<Real.pi) :
    Near (oldD (obs false a b d x e)) x (9*ρ/8) := by
  obtain ⟨k,l,h0,h1⟩ := raw_angles false a b d x e
  norm_num at h0 h1
  obtain ⟨_,w,q⟩ := weights g
  refine ⟨l,?_⟩
  unfold oldD; rw [h0,h1]
  rw [show -(6*x)+delta e 0+k*(2*Real.pi)+3*(2*x+delta e 1+l*(2*Real.pi)) =
      delta e 0+3*delta e 1+((k+3*l:ℤ):ℝ)*(2*Real.pi) by push_cast; ring,
    pr_shift, principal_small (lt_of_le_of_lt w safe)]
  obtain ⟨ql,qu⟩ := abs_le.mp q
  apply abs_le.mpr; constructor <;> linarith
end SwitchLC
