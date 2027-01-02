import Adaptive
noncomputable section
open SACQ SACQHardware
namespace SACQTwoRead

/-- A test at a specified observed first reading and a specified second setting.
Both candidate systems must allow the *same* first reading. -/
def cellOK (ε r : ℝ) (p : Probe) (y : ℝ) (v : Probe) :=
  ∀ a b : ℝ, I a → I b → |y-readCurve p a|≤ε → |y-readCurve p b|≤ε →
    |readCurve v b-readCurve v a|≤2*ε → |rfun b-rfun a|≤2*r

def twoStage (ε r : ℝ) :=
  ∃ (p : Probe) (v : ℝ→Probe) (f : ℝ×ℝ→ℝ), ∀ s : Two, ok s →
    ∀ y z : ℝ, |y-readout p s|≤ε → |z-readout (v y) s|≤ε → |f (y,z)-holdout 2 s|≤r

theorem twoStageModel (ε r : ℝ) : adaptive 2 ε r ↔ twoStage ε r := by
  constructor
  · rintro ⟨choose,estimate,acc⟩
    refine ⟨choose [],fun y => choose [y],fun yz => estimate [yz.2,yz.1],?_⟩
    intro s hs y z hy hz
    exact acc s hs [z,y] rfl ⟨⟨True.intro,hy⟩,hz⟩
  · rintro ⟨p,sel,f,h⟩
    let choose : List ℝ→Probe
      | [] => p
      | y::_ => sel y
    let est : List ℝ→ℝ
      | z::y::_ => f (y,z)
      | _ => 0
    refine ⟨choose,est,?_⟩
    intro s hs l len obs
    rcases l with _|⟨z,tail⟩
    · simp at len
    rcases tail with _|⟨y,tail⟩
    · simp at len
    rcases tail with _|⟨w,rest⟩
    · exact h s hs y z obs.1.2 obs.2
    · simp at len

/-- Exact feasibility interface for the adaptive two-read manuscript.  It only
removes the decoder and second response, *not* the task of constructing an
admissible second probe in every first-reading cell. -/
theorem adaptiveTwoCriterion (ε r : ℝ) :
    adaptive 2 ε r ↔ ∃ p : Probe, ∀ y : ℝ, ∃ v : Probe, cellOK ε r p y v := by
  rw [twoStageModel]
  constructor
  · rintro ⟨p,sel,f,acc⟩
    refine ⟨p,?_⟩
    intro y
    refine ⟨sel y,?_⟩
    intro a b ia ib ya yb close
    obtain ⟨s,hs,st⟩ := realize a ia
    obtain ⟨t,ht,tt⟩ := realize b ib
    let z := (readCurve (sel y) a+readCurve (sel y) b)/2
    obtain ⟨l,u⟩ := abs_le.mp close
    have aa := acc s hs y z (by rwa [readoutCurve p s hs,st]) (by
      rw [readoutCurve _ s hs,st]; apply abs_le.mpr; dsimp [z]; constructor <;> linarith)
    have bb := acc t ht y z (by rwa [readoutCurve p t ht,tt]) (by
      rw [readoutCurve _ t ht,tt]; apply abs_le.mpr; dsimp [z]; constructor <;> linarith)
    rw [(moments s hs).2.2.2,st] at aa
    rw [(moments t ht).2.2.2,tt] at bb
    obtain ⟨l1,u1⟩ := abs_le.mp aa
    obtain ⟨l2,u2⟩ := abs_le.mp bb
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rintro ⟨p,h⟩
    let sel : ℝ→Probe := fun y => Classical.choose (h y)
    have hc : ∀ y, cellOK ε r p y (sel y) := fun y => Classical.choose_spec (h y)
    let obs (a : ℝ) (yz : ℝ×ℝ) := I a ∧ |yz.1-readCurve p a|≤ε ∧ |yz.2-readCurve (sel yz.1) a|≤ε
    obtain ⟨f,hf⟩ := (SACQ.fiberCriterion 0 (fun a b => le_trans a b) realHasLubs obs
      (fun t => rfun t-r) (fun t => rfun t+r)).mpr (by
        rintro a b yz ⟨ia,ya,za⟩ ⟨ib,yb,zb⟩
        obtain ⟨lo1,hi1⟩ := abs_le.mp za
        obtain ⟨lo2,hi2⟩ := abs_le.mp zb
        have pp := hc yz.1 a b ia ib ya yb (abs_le.mpr ⟨by linarith,by linarith⟩)
        obtain ⟨l,u⟩ := abs_le.mp pp; linarith)
    refine ⟨p,sel,f,?_⟩
    intro s hs y z hy hz
    rw [readoutCurve p s hs] at hy
    rw [readoutCurve (sel y) s hs] at hz
    rw [(moments s hs).2.2.2]
    have g := hf (tr s) (y,z) ⟨(moments s hs).1,hy,hz⟩
    exact abs_le.mpr ⟨by linarith [g.1],by linarith [g.2]⟩

/-- Exact closed-cell obligations in midpoint/half-length coordinates. An
ordered pair with target half-gap larger than r must be distinguished by *more*
than twice the noise. Equality is not sufficient. -/
theorem cellBadChord (ε r : ℝ) (p : Probe) (y : ℝ) (v : Probe) :
    cellOK ε r p y v ↔ ∀ m h : ℝ, 0≤h → I (m-h) → I (m+h) →
      |y-readCurve p (m-h)|≤ε → |y-readCurve p (m+h)|≤ε →
      r<chord m h → 2*ε < |2*h*((v.B+2*m*v.A)/4)| := by
  constructor
  · intro c m h _ il ir ly ry bad
    by_contra! z
    rw [←exactSecant v] at z
    have b := c (m-h) (m+h) il ir ly ry z
    have g := gap m h il ir
    linarith [(abs_le.mp b).2]
  · intro hz a b ia ib ya yb h
    have ord (s t : ℝ) (le : s≤t) (i : I s) (j : I t) (ys : |y-readCurve p s|≤ε)
        (yt : |y-readCurve p t|≤ε) (k : |readCurve v t-readCurve v s|≤2*ε) :
        |rfun t-rfun s|≤2*r := by
      let m := (s+t)/2
      let h := (t-s)/2
      have il : m-h=s := by dsimp [m,h]; ring
      have ir : m+h=t := by dsimp [m,h]; ring
      have nl : 0≤h := by dsimp [h]; linarith
      have gg := gap m h (il ▸ i) (ir ▸ j)
      have nn : 0 ≤ chord m h := by
        have d1 : 0<15/8-(m-h) := by rw [il]; linarith [i.2]
        have d2 : 0<15/8-(m+h) := by rw [ir]; linarith [j.2]
        apply div_nonneg nl; nlinarith only [mul_pos d1 d2]
      rw [il,ir] at gg
      rw [abs_of_nonneg (by linarith : 0≤rfun t-rfun s)]
      by_contra! fail
      have sep := hz m h nl (il ▸ i) (ir ▸ j) (il ▸ ys) (ir ▸ yt) (by linarith)
      rw [←exactSecant v,il,ir] at sep; linarith
    rcases le_total a b with h'|h'
    · exact ord a b h' ia ib ya yb h
    · rw [abs_sub_comm]
      exact ord b a h' ib ia yb ya (by rwa [abs_sub_comm])

theorem twoReadExactBridge (ε r : ℝ) (p : Probe)
    (hsel : ∀ y : ℝ, ∃ v : Probe, ∀ m h : ℝ, 0≤h → I (m-h) → I (m+h) →
      |y-readCurve p (m-h)|≤ε → |y-readCurve p (m+h)|≤ε →
      r<chord m h → 2*ε < |2*h*((v.B+2*m*v.A)/4)|) :
    adaptive 2 ε r ∧ allFeasible ε r := by
  have a := (adaptiveTwoCriterion _ _).mpr ⟨p,by
    intro y; obtain ⟨v,hv⟩ := hsel y; exact ⟨v,(cellBadChord _ _ _ _ _).mpr hv⟩⟩
  exact ⟨a,adaptiveLower 2 ε r a⟩

#print axioms twoStageModel
#print axioms adaptiveTwoCriterion
#print axioms cellBadChord
#print axioms twoReadExactBridge
end SACQTwoRead
