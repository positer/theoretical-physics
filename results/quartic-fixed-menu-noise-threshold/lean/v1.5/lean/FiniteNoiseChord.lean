import MenuActual
noncomputable section
open SACQ SACQHardware Set
namespace SACQTwoRead.FiniteNoise
open ZLocal.Menu

/-- A fixed, data-independent read menu of genuine interval-bounded quartic probes.
The index may be empty, infinite, redundant, or noncompact. -/
def feasibleFor {ι : Type*} (P : ι → Probe) (ε r : ℝ) : Prop :=
  ∃ f : (ι → ℝ) → ℝ, ∀ s : Two, ok s → ∀ y : ι → ℝ,
    (∀ i, |y i - readout (P i) s| ≤ ε) → |f y - holdout 2 s| ≤ r

def closeFor {ι : Type*} (P : ι → Probe) (ε u v : ℝ) :=
  ∀ i, |readCurve (P i) v - readCurve (P i) u| ≤ 2*ε

theorem menuPairs {ι : Type*} (P : ι → Probe) (ε r : ℝ) :
    feasibleFor P ε r ↔ ∀ u v, I u → I v → closeFor P ε u v → |rfun v-rfun u|≤2*r := by
  constructor
  · rintro ⟨f,hf⟩ u v hu hv h
    obtain ⟨a,ha,at'⟩ := realize u hu
    obtain ⟨b,hb,bt⟩ := realize v hv
    let y (p : ι) := (readCurve (P p) u+readCurve (P p) v)/2
    have aa := hf a ha y (by
      intro p; rw [readoutCurve (P p) a ha,at']; obtain ⟨i,j⟩ := abs_le.mp (h p)
      apply abs_le.mpr; dsimp [y]; constructor <;> linarith)
    have bb := hf b hb y (by
      intro p; rw [readoutCurve (P p) b hb,bt]; obtain ⟨i,j⟩ := abs_le.mp (h p)
      apply abs_le.mpr; dsimp [y]; constructor <;> linarith)
    rw [(moments a ha).2.2.2,at'] at aa
    rw [(moments b hb).2.2.2,bt] at bb
    obtain ⟨a1,a2⟩ := abs_le.mp aa
    obtain ⟨b1,b2⟩ := abs_le.mp bb
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro hp
    let obs (t : ℝ) (y : ι→ℝ) := I t ∧ ∀ p, |y p-readCurve (P p) t|≤ε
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
      intro p; rw [←readoutCurve (P p) s hs]; exact hy p⟩
    rw [H.2.2.2]
    exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

def slopeSet {ι : Type*} (P : ι → Probe) (m : ℝ) : Set ℝ :=
  insert 0 (Set.range fun i => |slope (P i) m|)

def menuD {ι : Type*} (P : ι → Probe) (m : ℝ) := sSup (slopeSet P m)
theorem slopeSet_ne {ι : Type*} (P : ι → Probe) (m : ℝ) : (slopeSet P m).Nonempty := ⟨0, Or.inl rfl⟩
theorem slopeSet_bdd {ι : Type*} (P : ι → Probe) (m : ℝ) : BddAbove (slopeSet P m) := by
  obtain ⟨B,hB⟩ := actual_bdd m
  refine ⟨max 0 B, ?_⟩
  rintro v (rfl|⟨i,rfl⟩)
  · exact le_max_left _ _
  · exact (hB ⟨P i,rfl⟩).trans (le_max_right _ _)
theorem menuD_nonneg {ι : Type*} (P : ι → Probe) (m : ℝ) : 0 ≤ menuD P m :=
  le_csSup (slopeSet_bdd P m) (Or.inl rfl)
theorem slope_le_menuD {ι : Type*} (P : ι → Probe) (m : ℝ) (i : ι) : |slope (P i) m| ≤ menuD P m :=
  le_csSup (slopeSet_bdd P m) (Or.inr ⟨i,rfl⟩)

theorem allD (m : ℝ) : menuD id m = envelope m := by
  have pos : 0 ≤ envelope m := (abs_nonneg _).trans (le_csSup (actual_bdd m) ⟨ZLocal.probe 0 (by norm_num) (by norm_num),rfl⟩)
  apply le_antisymm
  · apply csSup_le (slopeSet_ne _ m)
    rintro v (rfl|⟨i,rfl⟩)
    · exact pos
    · exact le_csSup (actual_bdd m) ⟨i,rfl⟩
  · unfold envelope
    apply csSup_le (s := Set.range fun p : Probe => |slope p m|) ⟨_,⟨ZLocal.probe 0 (by norm_num) (by norm_num),rfl⟩⟩
    rintro v ⟨i,rfl⟩
    exact slope_le_menuD id m i

theorem close_iff {ι : Type*} (P : ι → Probe) {ε m h : ℝ} (he : 0 ≤ ε) (hh : 0 ≤ h) :
    closeFor P ε (m-h) (m+h) ↔ h * menuD P m ≤ ε := by
  have equiv (i : ι) : |readCurve (P i) (m+h) - readCurve (P i) (m-h)| ≤ 2*ε ↔
        h * |slope (P i) m| ≤ ε := by
    rw [exactSecant, abs_mul, abs_of_nonneg (show 0≤2*h by positivity)]
    change 2*h*|slope (P i) m| ≤ 2*ε ↔ _
    constructor <;> intro hx <;> linarith
  constructor
  · intro H
    rcases eq_or_lt_of_le hh with e|p
    · rw [←e,zero_mul]; exact he
    rw [mul_comm h]
    apply (le_div_iff₀ p).mp
    · apply csSup_le (slopeSet_ne _ m)
      rintro v (rfl|⟨i,rfl⟩)
      · exact div_nonneg he p.le
      · apply (le_div_iff₀ p).mpr
        simpa [mul_comm] using (equiv i).mp (H i)
  · intro H i
    exact (equiv i).mpr ((mul_le_mul_of_nonneg_left (slope_le_menuD P m i) hh).trans H)

def edge (m : ℝ) := 3/4-|m|
def reach {ι : Type*} (P : ι → Probe) (ε m : ℝ) :=
  if menuD P m = 0 then edge m else min (edge m) (ε/menuD P m)

theorem edge_iff {m h : ℝ} (hh : 0 ≤ h) : I (m-h) ∧ I (m+h) ↔ h ≤ edge m := by
  unfold I edge
  rw [show (h ≤ 3/4-|m|) ↔ (|m| ≤ 3/4-h) by constructor <;> intro x <;> linarith, abs_le]
  constructor
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    constructor <;> linarith
  · rintro ⟨a,b⟩
    constructor <;> constructor <;> linarith

theorem reach_nonneg {ι : Type*} (P : ι → Probe) {ε m : ℝ} (he : 0 ≤ ε) (hm : I m) :
    0 ≤ reach P ε m := by
  have k : 0≤edge m := (edge_iff (le_refl (0:ℝ))).mp (by simpa using And.intro hm hm)
  unfold reach
  split_ifs
  · exact k
  · exact le_min k (div_nonneg he (menuD_nonneg _ _))

theorem reach_iff {ι : Type*} (P : ι → Probe) {ε m h : ℝ} (he : 0≤ε) (hh : 0≤h) :
    h ≤ reach P ε m ↔ I (m-h) ∧ I (m+h) ∧ closeFor P ε (m-h) (m+h) := by
  rw [close_iff P he hh, ←and_assoc,edge_iff hh]
  unfold reach
  split_ifs with e
  · simp [e,he]
  · have dp := lt_of_le_of_ne (menuD_nonneg P m) (Ne.symm e)
    rw [le_min_iff, le_div_iff₀ dp]

theorem chordPosDen {m h : ℝ} (hl : I (m-h)) (hr : I (m+h)) :
    0 < (15/8-m)^2-h^2 := by
  have a : 0<15/8-(m-h) := by linarith [hl.2]
  have b : 0<15/8-(m+h) := by linarith [hr.2]
  nlinarith only [mul_pos a b]

theorem chordMono {m h k : ℝ} (h0 : 0≤h) (hk : h≤k)
    (hl : I (m-k)) (hr : I (m+k)) :
    chord m h ≤ chord m k := by
  have dk := chordPosDen hl hr
  have sq := pow_le_pow_left₀ h0 hk 2
  have dh : 0<(15/8-m)^2-h^2 := by linarith
  unfold chord
  apply (div_le_div_iff₀ (mul_pos (by norm_num) dh) (mul_pos (by norm_num) dk)).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (le_of_lt dk),
    mul_nonneg (le_trans h0 hk) (sub_nonneg.mpr sq)]

theorem chordCriterion {ι : Type*} (P : ι → Probe) {ε r : ℝ} (he : 0 ≤ ε) :
    feasibleFor P ε r ↔ ∀ m, I m → chord m (reach P ε m) ≤ r := by
  rw [menuPairs]
  constructor
  · intro hp m im
    have hr := reach_nonneg P he im
    obtain ⟨l,u,c⟩ := (reach_iff P he hr).mp (le_refl _)
    have bound := (abs_le.mp (hp _ _ l u c)).2
    rw [← gap m _ l u]; linarith
  · intro hp u v hu hv close
    have ordered (a b : ℝ) (ia : I a) (ib : I b) (ab : a≤b) (cl : closeFor P ε a b) :
        |rfun b-rfun a| ≤ 2*r := by
      let m := (a+b)/2
      let h := (b-a)/2
      have l : m-h=a := by dsimp [m,h]; ring
      have u' : m+h=b := by dsimp [m,h]; ring
      have hh : 0≤h := by dsimp [h]; linarith
      have im : I m := by dsimp [m,I]; constructor <;> linarith [ia.1,ia.2,ib.1,ib.2]
      have il : I (m-h) := l ▸ ia
      have ir : I (m+h) := u' ▸ ib
      have hh' := (reach_iff P he hh).mpr ⟨il,ir,by rwa [l,u']⟩
      obtain ⟨ll,uu,_⟩ := (reach_iff P he (reach_nonneg P he im)).mp (le_refl _)
      have hc := (chordMono hh hh' ll uu).trans (hp m im)
      have g := gap m h il ir
      have sign : 0 ≤ chord m h := div_nonneg hh (mul_pos (by norm_num) (chordPosDen il ir)).le
      rw [l,u'] at g
      rw [abs_of_nonneg (by linarith : 0≤rfun b-rfun a)]
      linarith
    rcases le_total u v with a|a
    · exact ordered u v hu hv a close
    · rw [abs_sub_comm]
      exact ordered _ _ hv hu a (fun i => by rw [abs_sub_comm]; exact close i)

def minimax {ι : Type*} (P : ι → Probe) (ε : ℝ) :=
  sSup ((fun m => chord m (reach P ε m)) '' {m | I m})

theorem minimax_iff {ι : Type*} (P : ι → Probe) {ε r : ℝ} (he : 0 ≤ ε) :
    feasibleFor P ε r ↔ minimax P ε ≤ r := by
  let vals := (fun m => chord m (reach P ε m)) '' {m | I m}
  have ne : vals.Nonempty := ⟨_,⟨0,by constructor <;> norm_num,rfl⟩⟩
  have ub : BddAbove vals := by
    refine ⟨1,?_⟩
    rintro x ⟨m,im,rfl⟩
    have a := reach_nonneg P he im
    obtain ⟨l,u,_⟩ := (reach_iff P he a).mp (le_refl _)
    have gm := gap m _ l u
    have low (s : ℝ) (j : I s) : 0≤rfun s := by
      have k : 0<30-16*s := by linarith [j.2]
      unfold rfun; positivity
    have high (s : ℝ) (j : I s) : rfun s≤1 := by
      have k : 0<30-16*s := by linarith [j.2]
      unfold rfun
      have H : 1/(30-16*s) ≤ 1/2 := (div_le_div_iff₀ k (by norm_num)).mpr (by linarith [j.2])
      linarith
    linarith [low _ l,high _ u]
  change feasibleFor P ε r ↔ sSup vals ≤ r
  rw [chordCriterion P he,csSup_le_iff ub ne]
  constructor
  · rintro h x ⟨m,im,rfl⟩; exact h m im
  · intro h m im; exact h _ ⟨m,im,rfl⟩

theorem all_minimax {ε r : ℝ} (he : 0≤ε) :
    allFeasible ε r ↔ minimax (id : Probe → Probe) ε ≤ r :=
  minimax_iff id he

#print axioms feasibleFor
#print axioms closeFor
#print axioms menuPairs
#print axioms slopeSet
#print axioms menuD
#print axioms slopeSet_ne
#print axioms slopeSet_bdd
#print axioms menuD_nonneg
#print axioms slope_le_menuD
#print axioms allD
#print axioms close_iff
#print axioms edge
#print axioms reach
#print axioms edge_iff
#print axioms reach_nonneg
#print axioms reach_iff
#print axioms chordPosDen
#print axioms chordMono
#print axioms chordCriterion
#print axioms minimax
#print axioms minimax_iff
#print axioms all_minimax
end SACQTwoRead.FiniteNoise
