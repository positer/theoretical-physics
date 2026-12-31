import Quartic

noncomputable section
open SACQ SACQHardware
namespace SACQTwoRead

def T3 := q 0 (-3) 0 4 0
def T4 := q 1 0 (-8) 0 8
def w (t : ℝ) : ℝ := 2*t^2-1/2

theorem boundedHardware : hw 0 (-3) 0 4 0 ∧ hw 1 0 (-8) 0 8 := by
  constructor
  · intro x l u
    unfold q
    apply abs_le.mpr
    have h := mul_nonneg (show 0≤1-x by linarith) (sq_nonneg (2*x+1))
    have k := mul_nonneg (show 0≤1+x by linarith) (sq_nonneg (2*x-1))
    constructor <;> nlinarith only [h,k]
  · intro x l u
    have h := mul_nonneg (show 0≤1-x by linarith) (show 0≤1+x by linarith)
    have k := mul_nonneg (sq_nonneg x) h
    unfold q
    apply abs_le.mpr
    constructor <;> nlinarith only [k,sq_nonneg (2*x^2-1)]

theorem trueReadouts (s : Two) (hs : ok s) :
    integral s T3 = tr s ∧ integral s T4 = w (tr s) := by
  unfold T3 T4
  rw [quarticResponse s hs,quarticResponse s hs]
  unfold g w
  constructor <;> ring

def feasible (ε r : ℝ) : Prop :=
  ∃ f : ℝ × ℝ → ℝ, ∀ s : Two, ok s → ∀ y : ℝ × ℝ,
    |y.1-integral s T3|≤ε → |y.2-integral s T4|≤ε →
    |f y-holdout 2 s|≤r

def pairs (ε r : ℝ) : Prop := ∀ u v, I u → I v →
  |v-u|≤2*ε → |w v-w u|≤2*ε → |rfun v-rfun u|≤2*r

theorem radiusPairs (ε r : ℝ) : feasible ε r ↔ pairs ε r := by
  constructor
  · rintro ⟨f,hf⟩ u v hu hv h1 h2
    obtain ⟨s,hs,st⟩ := realize u hu
    obtain ⟨z,hz,zt⟩ := realize v hv
    let y : ℝ×ℝ := ((u+v)/2,(w u+w v)/2)
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    have aa := hf s hs y (by rw [(trueReadouts s hs).1,st]; apply abs_le.mpr; dsimp [y]; constructor <;> linarith)
                         (by rw [(trueReadouts s hs).2,st]; apply abs_le.mpr; dsimp [y]; constructor <;> linarith)
    have bb := hf z hz y (by rw [(trueReadouts z hz).1,zt]; apply abs_le.mpr; dsimp [y]; constructor <;> linarith)
                         (by rw [(trueReadouts z hz).2,zt]; apply abs_le.mpr; dsimp [y]; constructor <;> linarith)
    rw [(moments s hs).2.2.2,st] at aa
    rw [(moments z hz).2.2.2,zt] at bb
    obtain ⟨a,b⟩ := abs_le.mp aa
    obtain ⟨c,d⟩ := abs_le.mp bb
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro h
    let obs (t : ℝ) (y : ℝ×ℝ) := I t ∧ |y.1-t|≤ε ∧ |y.2-w t|≤ε
    have hh := (SACQ.fiberCriterion 0 (fun i j => le_trans i j) realHasLubs obs
      (fun t => rfun t-r) (fun t => rfun t+r)).mpr (by
        rintro t v y ⟨ht,at',bt⟩ ⟨hv,av,bv⟩
        obtain ⟨l1,u1⟩ := abs_le.mp at'
        obtain ⟨l2,u2⟩ := abs_le.mp av
        obtain ⟨l3,u3⟩ := abs_le.mp bt
        obtain ⟨l4,u4⟩ := abs_le.mp bv
        have p := h t v ht hv (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)
        obtain ⟨i,j⟩ := abs_le.mp p
        linarith)
    obtain ⟨f,hf⟩ := hh
    refine ⟨f,?_⟩
    intro s hs y hy hz
    rw [(trueReadouts s hs).1] at hy
    rw [(trueReadouts s hs).2] at hz
    rw [(moments s hs).2.2.2]
    obtain ⟨i,j⟩ := hf (tr s) y ⟨(moments s hs).1,hy,hz⟩
    exact abs_le.mpr ⟨by linarith,by linarith⟩

def chord (m h : ℝ) := h/(16*((15/8-m)^2-h^2))
def allowed (ε m h : ℝ) := 0≤h ∧ I (m-h) ∧ I (m+h) ∧ h≤ε ∧ |4*m*h|≤ε

theorem gap (m h : ℝ) (hl : I (m-h)) (hr : I (m+h)) :
    (rfun (m+h)-rfun (m-h))/2 = chord m h := by
  have dl : 0 < 30-16*(m-h) := by linarith [hl.2]
  have dr : 0 < 30-16*(m+h) := by linarith [hr.2]
  have d : 0 < (15/8-m)^2-h^2 := by nlinarith only [mul_pos dl dr]
  unfold rfun chord
  apply (eq_div_iff (mul_pos (by norm_num : (0:ℝ)<16) d).ne').mpr
  field_simp [ne_of_gt dl,ne_of_gt dr]; ring

theorem radiusChords (ε r : ℝ) :
    feasible ε r ↔ ∀ m h, allowed ε m h → chord m h ≤ r := by
  rw [radiusPairs]
  constructor
  · intro p m h a
    obtain ⟨h0,hl,hr,he,h4⟩ := a
    have g4 := abs_le.mp h4
    have b := p (m-h) (m+h) hl hr (abs_le.mpr ⟨by linarith,by linarith⟩)
      (by apply abs_le.mpr; unfold w; constructor <;> nlinarith [g4.1,g4.2])
    rw [←gap m h hl hr]
    linarith [(abs_le.mp b).2]
  · intro p u v iu iv a b
    have ordered (x z : ℝ) (ix : I x) (iz : I z) (le : x≤z)
        (ap : |z-x|≤2*ε) (bp : |w z-w x|≤2*ε) : |rfun z-rfun x|≤2*r := by
      let m := (z+x)/2
      let h := (z-x)/2
      have left : m-h=x := by dsimp [m,h]; ring
      have right : m+h=z := by dsimp [m,h]; ring
      have h0 : 0≤h := by dsimp [h]; linarith
      have hle : h≤ε := by dsimp [h]; linarith [(abs_le.mp ap).2]
      have b' := abs_le.mp bp
      unfold w at b'
      have wle : |4*m*h|≤ε := by apply abs_le.mpr; dsimp [m,h]; constructor <;> nlinarith [b'.1,b'.2]
      have gm := gap m h (left ▸ ix) (right ▸ iz)
      have hc := p m h ⟨h0,left ▸ ix,right ▸ iz,hle,wle⟩
      have d : 0 < (15/8-m)^2-h^2 := by
        have az : 0 < 15/8-(m+h) := by rw [right]; linarith [iz.2]
        have ax : 0 < 15/8-(m-h) := by rw [left]; linarith [ix.2]
        nlinarith only [mul_pos ax az]
      have nn : 0≤chord m h := div_nonneg h0 (mul_pos (by norm_num) d).le
      rw [left,right] at gm
      rw [abs_of_nonneg (by linarith : 0≤rfun z-rfun x)]; linarith
    rcases le_total u v with l|l
    · exact ordered u v iu iv l a b
    · rw [abs_sub_comm]
      apply ordered v u iv iu l <;> rwa [abs_sub_comm]

#print axioms boundedHardware
#print axioms trueReadouts
#print axioms radiusPairs
#print axioms gap
#print axioms radiusChords
end SACQTwoRead
