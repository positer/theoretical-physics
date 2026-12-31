import TwoStage

noncomputable section
open SACQHardware
namespace SACQTwoRead

def slope (p : Probe) (m : ℝ) := (p.B+2*m*p.A)/4
def center (p : Probe) (m h : ℝ) := readCurve p m+p.A*h^2/4

theorem readCenter (p : Probe) (m h : ℝ) :
    readCurve p (m-h)=center p m h-h*slope p m ∧
    readCurve p (m+h)=center p m h+h*slope p m := by
  unfold center slope readCurve g
  constructor <;> ring

theorem absBoth (z d ε : ℝ) :
    (|z+d|≤ε ∧ |z-d|≤ε) ↔ |z|+|d|≤ε := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨u,v⟩ := abs_le.mp a
    obtain ⟨s,t⟩ := abs_le.mp b
    rcases le_total 0 z with hz|hz <;> rcases le_total 0 d with hd|hd
    · rw [abs_of_nonneg hz,abs_of_nonneg hd]; linarith
    · rw [abs_of_nonneg hz,abs_of_nonpos hd]; linarith
    · rw [abs_of_nonpos hz,abs_of_nonneg hd]; linarith
    · rw [abs_of_nonpos hz,abs_of_nonpos hd]; linarith
  · intro h
    exact ⟨(abs_add_le _ _).trans h,(abs_sub _ _).trans h⟩

theorem firstCell (p : Probe) (y m h ε : ℝ) :
    (|y-readCurve p (m-h)|≤ε ∧ |y-readCurve p (m+h)|≤ε) ↔
      |y-center p m h|+|h*slope p m|≤ε := by
  rw [(readCenter p m h).1,(readCenter p m h).2]
  rw [show y-(center p m h-h*slope p m)=(y-center p m h)+h*slope p m by ring,
    show y-(center p m h+h*slope p m)=(y-center p m h)-h*slope p m by ring]
  exact absBoth _ _ _

/-- Constructing a single second direction per first transcript is exactly what
remains for a claimed loss r. The correction A*h²/4 is part of the actual
first reading, not the tangent linearization. -/
theorem adaptiveExactCells (ε r : ℝ) : adaptive 2 ε r ↔
  ∃ p : Probe, ∀ y : ℝ, ∃ v : Probe, ∀ m h : ℝ, 0≤h → I (m-h) → I (m+h) →
    |y-center p m h|+|h*slope p m|≤ε → r<chord m h → ε < |h*slope v m| := by
  rw [adaptiveTwoCriterion]
  have eq (p : Probe) (y : ℝ) (v : Probe) :
      cellOK ε r p y v ↔ ∀ m h : ℝ, 0≤h → I (m-h) → I (m+h) →
        |y-center p m h|+|h*slope p m|≤ε → r<chord m h → ε < |h*slope v m| := by
    rw [cellBadChord]
    constructor
    · intro hyp m h nn il ir hc bad
      obtain ⟨l,u⟩ := (firstCell p y m h ε).mpr hc
      have z := hyp m h nn il ir l u bad
      rw [mul_assoc,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at z
      change ε < |h*((v.B+2*m*v.A)/4)|
      linarith
    · intro hyp m h nn il ir l u bad
      have z := hyp m h nn il ir ((firstCell p y m h ε).mp ⟨l,u⟩) bad
      rw [mul_assoc,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      unfold slope at z; linarith
  simp only [eq]

/-- Uniform first-transcript deviation relative to the critical half-length
h0 in the exact two-stage argument. This is finite algebra; no rate or
existence of a critical maximizer is asserted here. -/
theorem firstWindowError (p : Probe) (ε y m h h0 : ℝ)
    (n0 : 0≤h0) (hh : h0≤h)
    (hc : |y-readCurve p (m-h)|≤ε ∧ |y-readCurve p (m+h)|≤ε) :
    |y-center p m h0| ≤ ε-|h*slope p m|+|p.A| * (h^2-h0^2)/4 := by
  have hcc := (firstCell p y m h ε).mp hc
  have diff : center p m h-center p m h0=p.A*(h^2-h0^2)/4 := by unfold center; ring
  have ed : 0≤h^2-h0^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (show 0≤h+h0 by linarith)]
  have ab := abs_add_le (y-center p m h) (center p m h-center p m h0)
  rw [show y-center p m h+(center p m h-center p m h0)=y-center p m h0 by ring,
    diff,abs_div,abs_mul,abs_of_nonneg ed,abs_of_pos (by norm_num : (0:ℝ)<4)] at ab
  linarith

#print axioms readCenter
#print axioms absBoth
#print axioms firstCell
#print axioms adaptiveExactCells
#print axioms firstWindowError
end SACQTwoRead
