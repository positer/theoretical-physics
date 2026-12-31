import ExactPair
import Sharp
noncomputable section
open SACQ SACQHardware
namespace SACQTwoRead

structure Probe where
  c : ℝ
  d : ℝ
  e : ℝ
  B : ℝ
  A : ℝ
  legal : hw c d e B A

def readout (p : Probe) (s : Two) := integral s (q p.c p.d p.e p.B p.A)
def readCurve (p : Probe) (t : ℝ) := g p.c p.e p.B p.A t
def allClose (ε u v : ℝ) := ∀ p : Probe, |readCurve p v-readCurve p u|≤2*ε

theorem readoutCurve (p : Probe) (s : Two) (hs : ok s) :
    readout p s = readCurve p (tr s) := quarticResponse s hs _ _ _ _ _

theorem exactSecant (p : Probe) (m h : ℝ) :
    readCurve p (m+h)-readCurve p (m-h) = 2*h*((p.B+2*m*p.A)/4) := by
  unfold readCurve g
  ring

def allFeasible (ε r : ℝ) : Prop :=
  ∃ f : (Probe→ℝ)→ℝ, ∀ s : Two, ok s → ∀ y : Probe→ℝ,
    (∀ p, |y p-readout p s|≤ε) → |f y-holdout 2 s|≤r

theorem allRadius (ε r : ℝ) :
    allFeasible ε r ↔ ∀ u v, I u → I v → allClose ε u v → |rfun v-rfun u|≤2*r := by
  constructor
  · rintro ⟨f,hf⟩ u v hu hv h
    obtain ⟨a,ha,at'⟩ := realize u hu
    obtain ⟨b,hb,bt⟩ := realize v hv
    let y (p : Probe) := (readCurve p u+readCurve p v)/2
    have aa := hf a ha y (by
      intro p; rw [readoutCurve p a ha,at']; obtain ⟨i,j⟩ := abs_le.mp (h p)
      apply abs_le.mpr; dsimp [y]; constructor <;> linarith)
    have bb := hf b hb y (by
      intro p; rw [readoutCurve p b hb,bt]; obtain ⟨i,j⟩ := abs_le.mp (h p)
      apply abs_le.mpr; dsimp [y]; constructor <;> linarith)
    rw [(moments a ha).2.2.2,at'] at aa
    rw [(moments b hb).2.2.2,bt] at bb
    obtain ⟨a1,a2⟩ := abs_le.mp aa
    obtain ⟨b1,b2⟩ := abs_le.mp bb
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro hp
    let obs (t : ℝ) (y : Probe→ℝ) := I t ∧ ∀ p, |y p-readCurve p t|≤ε
    obtain ⟨f,hf⟩ := (SACQ.fiberCriterion 0 (fun x y => le_trans x y) realHasLubs obs
      (fun t => rfun t-r) (fun t => rfun t+r)).mpr (by
        rintro x z y ⟨ix,hx⟩ ⟨iz,hz⟩
        have pair := hp x z ix iz (by
          intro p
          obtain ⟨a,b⟩ := abs_le.mp (hx p)
          obtain ⟨c,d⟩ := abs_le.mp (hz p)
          exact abs_le.mpr ⟨by linarith,by linarith⟩)
        obtain ⟨lo,hi⟩ := abs_le.mp pair; linarith)
    refine ⟨f,?_⟩
    intro s hs y hy
    have H := moments s hs
    have h := hf (tr s) y ⟨H.1,by
      intro p; rw [←readoutCurve p s hs]; exact hy p⟩
    rw [H.2.2.2]
    exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

/-- Histories are stored with the newest reading at the head.  Each query may
depend arbitrarily on all previous readings, without a continuity assumption. -/
def transcript (choose : List ℝ → Probe) (ε : ℝ) (s : Two) : List ℝ→Prop
  | [] => True
  | y::past => transcript choose ε s past ∧ |y-readout (choose past) s|≤ε

def adaptive (n : ℕ) (ε r : ℝ) :=
  ∃ (choose : List ℝ→Probe) (estimate : List ℝ→ℝ), ∀ s : Two, ok s →
    ∀ ys : List ℝ, ys.length=n → transcript choose ε s ys → |estimate ys-holdout 2 s|≤r

theorem commonTranscript (choose : List ℝ→Probe) (ε : ℝ) (a b : Two)
    (h : ∀ p, |readout p b-readout p a|≤2*ε) (n : ℕ) :
    ∃ ys : List ℝ, ys.length=n ∧ transcript choose ε a ys ∧ transcript choose ε b ys := by
  induction n with
  | zero => exact ⟨[],rfl,True.intro,True.intro⟩
  | succ n ih =>
    obtain ⟨ys,len,ha,hb⟩ := ih
    let p := choose ys
    let y := (readout p a+readout p b)/2
    obtain ⟨i,j⟩ := abs_le.mp (h p)
    refine ⟨y::ys,by simp [len],⟨ha,?_⟩,⟨hb,?_⟩⟩
    · change |y-readout p a|≤ε
      apply abs_le.mpr; dsimp [y]; constructor <;> linarith
    · change |y-readout p b|≤ε
      apply abs_le.mpr; dsimp [y]; constructor <;> linarith

theorem adaptiveLower (n : ℕ) (ε r : ℝ) (h : adaptive n ε r) :
    allFeasible ε r := by
  apply (allRadius _ _).mpr
  rintro u v hu hv hh
  obtain ⟨a,ha,at'⟩ := realize u hu
  obtain ⟨b,hb,bt⟩ := realize v hv
  obtain ⟨choose,estimate,acc⟩ := h
  obtain ⟨ys,len,h1,h2⟩ := commonTranscript choose ε a b (by
    intro p; rw [readoutCurve p b hb,readoutCurve p a ha,at',bt]; exact hh p) n
  have ra := acc a ha ys len h1
  have rb := acc b hb ys len h2
  rw [(moments a ha).2.2.2,at'] at ra
  rw [(moments b hb).2.2.2,bt] at rb
  obtain ⟨a1,a2⟩ := abs_le.mp ra
  obtain ⟨b1,b2⟩ := abs_le.mp rb
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem allEndpoints {ε : ℝ} (he : 3/4≤ε) : allClose ε (-(3/4)) (3/4) := by
  intro p
  have k := abs_le.mp (sharpCubic _ _ _ _ _ p.legal)
  apply abs_le.mpr
  unfold readCurve g
  constructor <;> nlinarith only [k.1,k.2,he]

theorem universalSaturationLower {ε r : ℝ} (he : 3/4≤ε) (h : allFeasible ε r) :
    1/63≤r := by
  have p := (allRadius _ _).mp h (-(3/4)) (3/4)
    (by constructor <;> norm_num) (by constructor <;> norm_num) (allEndpoints he)
  norm_num [rfun] at p
  linarith

/-- No readings are needed at saturation: the midrange of the complete target
interval is a constant rule.  Repeated readouts need not be independent. -/
theorem constantRule (s : Two) (hs : ok s) : |(rfun (3/4)+rfun (-(3/4)))/2-holdout 2 s|≤1/63 := by
  obtain ⟨ht,_,_,hf⟩ := moments s hs
  rw [hf]
  obtain ⟨l,u⟩ := ht
  unfold rfun
  norm_num
  have d : 0<30-16*tr s := by linarith
  have lo : (1:ℝ)/42 ≤ 1/(30-16*tr s) := (div_le_div_iff₀ (by norm_num) d).mpr (by linarith)
  have hi : (1:ℝ)/(30-16*tr s) ≤ 1/18 := (div_le_div_iff₀ d (by norm_num)).mpr (by linarith)
  simp only [one_div] at lo hi
  norm_num at lo hi
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem adaptiveSaturation (n : ℕ) (ε r : ℝ) (he : 3/4≤ε) :
    adaptive n ε r ↔ 1/63≤r := by
  constructor
  · intro h; exact universalSaturationLower he (adaptiveLower n ε r h)
  · intro h
    refine ⟨fun _ => ⟨0,-3,0,4,0,boundedHardware.1⟩,
      fun _ => (rfun (3/4)+rfun (-(3/4)))/2,?_⟩
    intro s hs _ _ _
    exact (constantRule s hs).trans h

theorem allSaturation (ε r : ℝ) (he : 3/4≤ε) :
    allFeasible ε r ↔ 1/63≤r := by
  constructor
  · exact universalSaturationLower he
  · intro h
    exact adaptiveLower 0 ε r ((adaptiveSaturation 0 ε r he).mpr h)

#print axioms readoutCurve
#print axioms exactSecant
#print axioms allRadius
#print axioms commonTranscript
#print axioms adaptiveLower
#print axioms allEndpoints
#print axioms universalSaturationLower
#print axioms constantRule
#print axioms adaptiveSaturation
#print axioms allSaturation
end SACQTwoRead
