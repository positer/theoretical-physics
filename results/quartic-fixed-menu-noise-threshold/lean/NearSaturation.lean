import FiniteNoiseChord
noncomputable section
open SACQ SACQHardware Set
namespace SACQTwoRead.FiniteNoise.Near
open ZLocal

def t0 (v : ℝ) := T v
def h0 (v : ℝ) := 3/4-t0 v
def noise (v : ℝ) := h0 v * D v
def value (v : ℝ) := chord (t0 v) (h0 v)
def one (v : ℝ) (hv : 0≤v) (v1 : v≤1/16) : Unit → Probe :=
   fun _ => probe v hv (by linarith)

theorem tBounds {v : ℝ} (hv : 0≤v) (v1 : v≤1/16) : 0≤t0 v ∧ t0 v≤1/16 := by
  have p := pow_le_pow_left₀ hv v1 3
  norm_num at p
  unfold t0 T; constructor
  · positivity
  · linarith

theorem bounds {v : ℝ} (hv : 0≤v) (v1 : v≤1/16) :
    0<h0 v ∧ h0 v≤3/4 ∧ I (t0 v-h0 v) ∧ I (t0 v+h0 v) := by
  obtain ⟨a,b⟩ := tBounds hv v1
  dsimp [h0,I]; constructor <;> [linarith; skip]
  constructor <;> [linarith; skip]
  constructor <;> constructor <;> linarith

theorem noisePos {v : ℝ} (hv : 0≤v) (v1 : v≤1/16) : 0<noise v := by
  have a := pow_le_pow_left₀ hv v1 2
  have b := pow_le_pow_left₀ hv v1 4
  norm_num at a b
  exact mul_pos (bounds hv v1).1 (one_div_pos.mpr (mul_pos (by linarith) (by linarith)))

theorem radialSlopeBudget {m h v : ℝ} (hv : 0≤v) (v1 : v≤1/16)
    (im : I m) (hm : m≤t0 v) (hh : 0≤h)
    (cl : closeFor (one v hv v1) (noise v) (m-h) (m+h)) :
    h - h0 v ≤ h0 v*(t0 v-m)/2 := by
  let N := U v+4*v*m
  have a := pow_le_pow_left₀ hv v1 2
  have b := pow_le_pow_left₀ hv v1 4
  norm_num at a b
  have slopeControl : 8*v < N := by
    dsimp [N,U]
    nlinarith only [hv,v1,a,b,mul_nonneg hv (show 0≤m+3/4 by linarith [im.1])]
  have npos : 0<N := by linarith
  have hv' : v≤2/5 := by linarith
  have hb := ((close_iff _ (noisePos hv v1).le hh).mp cl)
  have lo := mul_le_mul_of_nonneg_left (slope_le_menuD (one v hv v1) m ()) hh
  change h*|slope (probe v hv hv') m| ≤ _ at lo
  rw [tangentAt,abs_of_pos (div_pos npos (kpos hv hv'))] at lo
  have de : D v=(U v+4*v*t0 v)/K v :=
    (extremalAt v hv hv').symm.trans (tangentAt v _ hv hv')
  unfold noise at hb
  rw [de] at hb
  have hc := lo.trans hb
  rw [mul_div_assoc',mul_div_assoc'] at hc
  have hc' := (div_le_div_iff_of_pos_right (kpos hv hv')).mp hc
  apply (mul_le_mul_iff_left₀ npos).mp
  have q := mul_nonneg (mul_nonneg (bounds hv v1).1.le (sub_nonneg.mpr hm)) (sub_nonneg.mpr slopeControl.le)
  change h*N≤h0 v*(U v+4*v*t0 v) at hc'
  dsimp [N] at *
  nlinarith only [hc',q]

theorem leftChord {m h v : ℝ} (hv : 0≤v) (v1 : v≤1/16)
    (im : I m) (hm : m≤t0 v) (hh : 0≤h) (hl : I (m-h)) (hr : I (m+h))
    (cl : closeFor (one v hv v1) (noise v) (m-h) (m+h)) :
    chord m h ≤ value v := by
  obtain ⟨tL,tU⟩ := tBounds hv v1
  obtain ⟨hL,hU,il,ir⟩ := bounds hv v1
  have hU' : h≤3/4 := by linarith [hl.1,hr.2]
  have dh := radialSlopeBudget hv v1 im hm hh cl
  let C := (15/8-t0 v)^2+h*h0 v
  have cpos : 0≤C := by dsimp [C]; positivity
  have cup : C≤9/2 := by
    dsimp [C]
    have sq := mul_nonneg tL (show 0≤(15/4)-t0 v by linarith)
    nlinarith only [sq,mul_le_mul hU' hU hL.le (by norm_num : (0:ℝ)≤3/4)]
  have ds : 9/4 ≤ (15/8-m)+(15/8-t0 v) := by linarith
  have dd : 0≤h0 v*(t0 v-m) := mul_nonneg hL.le (sub_nonneg.mpr hm)
  have w1 := mul_le_mul_of_nonneg_right dh cpos
  have w2 := mul_le_mul_of_nonneg_left cup (show 0≤h0 v*(t0 v-m)/2 by positivity)
  have w3 := mul_le_mul_of_nonneg_left ds dd
  unfold value chord
  apply (div_le_div_iff₀ (mul_pos (by norm_num) (chordPosDen hl hr))
                         (mul_pos (by norm_num) (chordPosDen il ir))).mpr
  dsimp [C] at w1 w2
  nlinarith only [w1,w2,w3]

theorem rmono {a b : ℝ} (ia : I a) (ib : I b) (ab : a≤b) : rfun a≤rfun b := by
  unfold rfun; apply add_le_add_right
  apply (div_le_div_iff₀ (by linarith [ia.2]) (by linarith [ib.2])).mpr
  linarith

theorem rightChord {m h v : ℝ} (hv : 0≤v) (v1 : v≤1/16)
    (hm : t0 v≤m) (hl : I (m-h)) (hr : I (m+h)) : chord m h≤value v := by
  obtain ⟨_,_,il,ir⟩ := bounds hv v1
  have lo := rmono il hl (show t0 v-h0 v≤m-h by dsimp [h0]; linarith [hr.2])
  have up := rmono hr ir (show m+h≤t0 v+h0 v by dsimp [h0]; linarith [hr.2])
  unfold value; rw [←gap _ _ hl hr,←gap _ _ il ir]; linarith

theorem singleAttains {v : ℝ} (hv : 0≤v) (v1 : v≤1/16) :
    feasibleFor (one v hv v1) (noise v) (value v) := by
  rw [chordCriterion _ (noisePos hv v1).le]
  intro m im
  let h := reach (one v hv v1) (noise v) m
  have hh : 0≤h := reach_nonneg _ (noisePos hv v1).le im
  obtain ⟨hl,hr,cl⟩ := (reach_iff _ (noisePos hv v1).le hh).mp (le_refl _)
  rcases le_total m (t0 v) with hm | hm
  · exact leftChord hv v1 im hm hh hl hr cl
  · exact rightChord hv v1 hm hl hr

theorem universalWitness {ι : Type*} (P' : ι → Probe) {v : ℝ} (hv : 0≤v) (v1 : v≤1/16) :
    closeFor P' (noise v) (t0 v-h0 v) (t0 v+h0 v) := by
  intro i
  rw [exactSecant,abs_mul,abs_of_nonneg (show 0≤2*h0 v by linarith [(bounds hv v1).1])]
  change 2*h0 v*|slope (P' i) (T v)|≤2*(h0 v*D v)
  have w := mul_le_mul_of_nonneg_left (abs_slope_le hv (by linarith : v≤2/5) (P' i)) (bounds hv v1).1.le
  linarith

theorem universalLower {ι : Type*} (P' : ι → Probe) {v r : ℝ} (hv : 0≤v) (v1 : v≤1/16)
    (hp : feasibleFor P' (noise v) r) : value v≤r := by
  obtain ⟨_,_,il,ir⟩ := bounds hv v1
  have H := (abs_le.mp ((menuPairs _ _ _).mp hp _ _ il ir (universalWitness P' hv v1))).2
  unfold value; rw [←gap _ _ il ir]; linarith

theorem toAll {ι : Type*} (P : ι → Probe) {ε r : ℝ}
    (hu : feasibleFor P ε r) : feasibleFor (id : Probe → Probe) ε r := by
  obtain ⟨f,hf⟩ := hu
  refine ⟨fun y => f (fun i => y (P i)),?_⟩
  intro a ha y hy
  exact hf a ha (fun i => y (P i)) (fun i => hy (P i))

theorem certEq {ι : Type*} (P : ι → Probe) {ε r : ℝ}
    (he : 0≤ε) (hu : feasibleFor P ε r)
    (low : ∀ k, feasibleFor P ε k → r≤k) : minimax P ε=r :=
  le_antisymm ((minimax_iff P he).mp hu) (low (minimax P ε)
    ((minimax_iff P he).mpr (le_refl (minimax P ε))))

theorem exactFixedAndAll {v : ℝ} (hv : 0≤v) (v1 : v≤1/16) :
    minimax (one v hv v1) (noise v) = value v ∧ minimax (id : Probe → Probe) (noise v) = value v := by
  have he := (noisePos hv v1).le
  have hu := singleAttains hv v1
  constructor
  · exact certEq (one v hv v1) he hu (fun k hp => universalLower (one v hv v1) hv v1 hp)
  · exact certEq (id : Probe → Probe) he (toAll _ hu)
      (fun k hp => universalLower (id : Probe → Probe) hv v1 hp)

#print axioms tBounds
#print axioms bounds
#print axioms noisePos
#print axioms radialSlopeBudget
#print axioms leftChord
#print axioms rightChord
#print axioms singleAttains
#print axioms universalWitness
#print axioms universalLower
#print axioms exactFixedAndAll
end SACQTwoRead.FiniteNoise.Near
