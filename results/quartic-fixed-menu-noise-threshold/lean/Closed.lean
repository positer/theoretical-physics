import Gate
open SACQ SACQHardware SACQChord SACQActual SACQDecoder SACQGate
noncomputable section
namespace SACQClosed
def ell (t : ℝ) := 21*t/(2*(3+4*t))
def rho (t : ℝ) := 9*t/(2*(7-4*t))
def margin (B A t : ℝ) :=
  min (ell t*(B-(3/2-ell t)*A)/4) (rho t*(B+(3/2-rho t)*A)/4)

theorem twoEndpoints (B A t : ℝ) (t0 : 0≤t) (t1 : t≤1) :
    edge B A (32*t/63)=margin B A t := by
  have p : 0<3+4*t := by linarith
  have m : 0<7-4*t := by linarith
  have r1 : L+32*t/63=8*(3+4*t)/63 := by unfold L; ring
  have r2 : H-32*t/63=8*(7-4*t)/63 := by unfold H; ring
  have lo : tau Z L= -(3/4:ℝ) := by norm_num [tau,Z,L]
  have hi : tau Z H= (3/4:ℝ) := by norm_num [tau,Z,H]
  have le1 : tau Z (L+32*t/63)= -(3/4:ℝ)+ell t := by
    rw [r1]; unfold tau Z ell
    generalize h : 3+4*t=w at p ⊢
    field_simp [p.ne']; rw [←h]; ring
  have le2 : tau Z (H-32*t/63)= (3/4:ℝ)-rho t := by
    rw [r2]; unfold tau Z rho
    generalize h : 7-4*t=w at m ⊢
    field_simp [m.ne']; rw [←h]; ring
  unfold edge margin gap obs
  rw [sub_add_cancel,lo,hi,le1,le2]
  congr 1 <;> ring

/-- Fixed-hardware full tight interior tolerance test. τ is any two-atom prior
 with EX=0, EX²=1/4, f is arbitrary, the datum is the genuine E[q]. The
 inequality is valid without assuming the polynomial bounded. To *optimize*
 across physical hardware one still must impose the independent predicate hw. -/
theorem exactFixed (c d e B A ε t : ℝ) (hε : 0≤ε) (tp : 0<t) (tu : t<1)
    (hA : 0≤A) (bpos : 3*A/2<B) :
    (∃ f : ℝ→ℝ, ∀ m : Two, ok m → ∀ y : ℝ,
      |y-integral m (q c d e B A)|≤ε → |f y-holdout 2 m|≤t/63)
    ↔ 2*ε ≤ margin B A t := by
  have rt : 32*(t/63)<H-L := by unfold H L; linarith
  rw [singleWidth c d e B A ε (t/63) hε (by positivity) rt hA bpos]
  rw [show 32*(t/63)=32*t/63 by ring,twoEndpoints B A t tp.le tu.le]

#print axioms twoEndpoints
#print axioms exactFixed
end SACQClosed

