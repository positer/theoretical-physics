import Closed
import ZSupport
open SACQ SACQHardware SACQChord SACQActual SACQDecoder SACQGate SACQClosed
noncomputable section
namespace SACQOuter
def PairOK (B A ε r : ℝ) : Prop :=
  ∀ a b : ℝ, I a → I b → |(b-a)*(B+A*(b+a))/4|≤2*ε → |rfun b-rfun a|≤2*r

theorem physicalNormalize (ε r : ℝ) (he : 0≤ε) : achievable ε r ↔
    ∃ c d e B A : ℝ, 0≤B ∧ hw c d e B A ∧ PairOK B A ε r := by
  rw [show achievable ε r ↔ _ from hardwareRisk ε r he]
  constructor
  · rintro ⟨c,d,e,B,A,hw',pair⟩
    by_cases b : 0≤B
    · exact ⟨c,d,e,B,A,b,hw',pair⟩
    · refine ⟨-c,-d,-e,-B,-A,by linarith,?_,?_⟩
      · intro x lo hi
        rw [show q (-c) (-d) (-e) (-B) (-A) x = -q c d e B A x by unfold q; ring,abs_neg]
        exact hw' x lo hi
      · intro a b ha hb h
        rw [show (b-a)*(-B+-A*(b+a))/4 = -((b-a)*(B+A*(b+a))/4) by ring,abs_neg] at h
        exact pair a b ha hb h
  · rintro ⟨c,d,e,B,A,_,hh,hp⟩; exact ⟨c,d,e,B,A,hh,hp⟩

theorem targetMonotone {a b : ℝ} (ha : I a) (hb : I b) (ab : a≤b) :
    rfun a ≤ rfun b := by
  unfold rfun
  have h := (one_div_le_one_div_of_le (by linarith [hb.2] : 0<30-16*b)
    (by linarith : 30-16*b≤30-16*a))
  linarith only [h]

/-- All signatures: a negative signed far chord can be extended on one
side to two genuine priors with exactly equal data and still larger target gap. -/
theorem directedFar {B A ε r a b : ℝ} (B0 : 0≤B) (e0 : 0≤ε) (r0 : 0≤r)
    (pair : PairOK B A ε r) (ha : I a) (hb : I b) (far : 2*r<rfun b-rfun a) :
    2*ε < (b-a)*(B+A*(b+a))/4 := by
  have ab : a<b := by
    by_contra! h
    linarith only [targetMonotone hb ha h,far,r0]
  have nz : 2*ε < |(b-a)*(B+A*(b+a))/4| := by
    by_contra! bad
    exact (not_lt_of_ge (le_trans (le_abs_self _) (pair a b ha hb bad))) far
  suffices s : 0≤B+A*(b+a) by
    rwa [abs_of_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr ab.le) s) (by norm_num))] at nz
  by_contra! bad
  rcases lt_trichotomy A 0 with An|Az|Ap
  · let u := -B/A-b
    have id : A*(u+b) = -B := by dsimp [u]; field_simp [An.ne] <;> ring
    have le : u≤a := by
      by_contra! h
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg An.le (sub_nonneg.mpr h.le),id,bad]
    have lo : -(3/4:ℝ) ≤ u := by
      by_contra! h
      have aux : u+b<0 := by linarith only [h,hb.2]
      linarith only [mul_pos_of_neg_of_neg An aux,id,B0]
    have hu : I u := ⟨lo,le.trans ha.2⟩
    have ker : (b-u)*(B+A*(b+u))/4=0 := by rw [add_comm b u]; rw [id]; ring
    have col := pair u b hu hb (by rw [ker,abs_zero]; linarith)
    linarith only [le_abs_self (rfun b-rfun u),col,targetMonotone hu ha le,far]
  · subst A; linarith
  · let v := -B/A-a
    have id : A*(v+a) = -B := by dsimp [v]; field_simp [Ap.ne'] <;> ring
    have le : b≤v := by
      by_contra! h
      nlinarith only [mul_nonneg Ap.le (sub_nonneg.mpr h.le),id,bad]
    have hi : v≤3/4 := by
      by_contra! h
      have aux : 0<v+a := by linarith only [h,ha.1]
      linarith only [mul_pos Ap aux,id,B0]
    have hv : I v := ⟨hb.1.trans le,hi⟩
    have ker : (v-a)*(B+A*(v+a))/4=0 := by rw [id]; ring
    have col := pair a v ha hv (by rw [ker,abs_zero]; linarith)
    linarith only [le_abs_self (rfun v-rfun a),col,targetMonotone hb hv le,far]

theorem signedEdgeForFar {B A ε r : ℝ} (B0 : 0≤B) (e0 : 0≤ε) (r0 : 0≤r)
    (pair : PairOK B A ε r) {k : ℝ} (far : 32*r<k) (top : k≤H-L) : 2*ε<edge B A k := by
  have kp : 0<k := by linarith
  have atBase (g : ℝ) (lo : L≤g) (hi : g+k≤H) : 2*ε<gap Z B A k g := by
    obtain ⟨m,n,hm,hn,d,w⟩ := realizeChord 0 0 0 B A k g kp lo hi
    rw [(moments m hm).2.2.2,(moments n hn).2.2.2] at d
    have s := directedFar B0 e0 r0 pair (moments m hm).1 (moments n hn).1
        (by linarith only [far,d])
    rw [quarticDifference m n hm hn] at w
    exact s.trans_eq w
  exact lt_min (atBase L le_rfl (by linarith)) (atBase (H-k) (by linarith) (by linarith))

/-- Necessary at the closed boundary for the full sign-normalized feasible set,
including negative quartic, folded response, zero cubic, and zero noise. -/
theorem closedNecessary {B A ε t : ℝ} (B0 : 0≤B) (e0 : 0≤ε)
    (tp : 0<t) (tu : t<1) (pair : PairOK B A ε (t/63)) : 2*ε≤margin B A t := by
  let p := 32*t/63
  have p0 : 0≤p := by dsimp [p]; positivity
  have rt : p<H-L := by unfold p H L; linarith
  change 2*ε≤margin B A t
  rw [←twoEndpoints B A t tp.le tu.le]
  change 2*ε≤edge B A p
  by_contra! bad
  obtain ⟨δ,δp,small⟩ := (Metric.continuousAt_iff.mp (edgeContinuous B A p p0 rt.le))
    (2*ε-edge B A p) (sub_pos.mpr bad)
  let h:=min δ (H-L-p)/2
  have room : 0<H-L-p := by linarith
  have hp : 0<h := div_pos (lt_min δp room) (by norm_num)
  have hδ : h<δ := by have w:=min_le_left δ (H-L-p); dsimp [h]; linarith only [w,δp]
  have ht : h<H-L-p := by have w:=min_le_right δ (H-L-p); dsimp [h]; linarith only [w,room]
  have near : dist (p+h) p<δ := by rw [Real.dist_eq]; simpa [abs_of_pos hp] using hδ
  have clos:=small near
  rw [Real.dist_eq] at clos
  have big:=signedEdgeForFar B0 e0 (by positivity : 0≤t/63) pair (k:=p+h)
    (by dsimp [p]; linarith only [hp]) (by linarith only [ht])
  linarith only [(abs_lt.mp clos).2,big]
#print axioms physicalNormalize
#print axioms targetMonotone
#print axioms directedFar
#print axioms signedEdgeForFar
#print axioms closedNecessary
end SACQOuter
