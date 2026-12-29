import Actual
open SACQ SACQHardware SACQChord SACQActual
noncomputable section
namespace SACQDecoder
def edge (B A k : ℝ) := min (gap Z B A k L) (gap Z B A k (H-k))

theorem oriented (m n : Two) (hm : ok m) (hn : ok n) (k : ℝ) (hk : 0<k)
    (h : holdout 2 n - holdout 2 m = k/16) (B A : ℝ) (hA : 0≤A)
    (hB : 3*A/2≤B) (c d e : ℝ) :
    0 ≤ integral n (q c d e B A)-integral m (q c d e B A) := by
  obtain ⟨lm,um⟩ := (moments m hm).1
  obtain ⟨ln,un⟩ := (moments n hn).1
  rw [(moments m hm).2.2.2,(moments n hn).2.2.2] at h
  have ord : tr m≤tr n := by
    by_contra! hh
    have z := one_div_le_one_div_of_le (by linarith : 0<30-16*tr m)
      (by linarith : 30-16*tr m≤30-16*tr n)
    unfold rfun at h; linarith only [hk,h,z]
  have q := mul_le_mul_of_nonneg_left (by linarith : -(3/2:ℝ)≤tr n+tr m) hA
  have kpos : 0≤ B+A*(tr n+tr m) := by linarith only [q,hB]
  rw [quarticDifference m n hm hn]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr ord) kpos) (by norm_num)

/-- Exact inverse reduction for any monotone signed quartic including all
  optimal directions in the preceding paper's short sector. Arbitrary
  lower coefficients and estimators, and closed deterministic error balls.
  The remaining scalar criterion has just two endpoint branches. -/
theorem inverse (c d e B A ε r : ℝ) (hε : 0≤ε) (hr : 0≤r)
    (hA : 0≤A) (hB : 3*A/2≤B) :
    (∃ f : ℝ→ℝ, ∀ m : Two, ok m → ∀ y : ℝ,
      |y-integral m (q c d e B A)|≤ε → |f y-holdout 2 m|≤r)
    ↔ ∀ k : ℝ, 0<k → k≤H-L → 32*r<k → 2*ε<edge B A k := by
  constructor
  · rintro ⟨f,hf⟩ k hk hk1 kr
    have least:=physicalMinimum c d e B A k hA hk hk1
    obtain ⟨m,n,hm,hn,hgap,readout⟩ := least.1
    change _ = edge B A k at readout
    by_contra! bad
    let a:=integral m (q c d e B A)
    let b:=integral n (q c d e B A)
    have bn : 0≤b-a := oriented m n hm hn k hk hgap B A hA hB c d e
    change b-a=edge B A k at readout
    let y:=(a+b)/2
    have e₁ : |y-a|≤ε := by apply abs_le.mpr; dsimp [y]; constructor <;> linarith only [bn,readout,bad,hε]
    have e₂ : |y-b|≤ε := by apply abs_le.mpr; dsimp [y]; constructor <;> linarith only [bn,readout,bad,hε]
    obtain ⟨v1,v2⟩:=abs_le.mp (hf m hm y e₁)
    obtain ⟨v3,v4⟩:=abs_le.mp (hf n hn y e₂)
    linarith only [hgap,kr,v2,v3]
  · intro certified
    apply (quarticRisk c d e B A ε r hε).mpr
    have directed (a b : ℝ) (ha : I a) (hb : I b) (far : 2*r < rfun b-rfun a) :
        2*ε < (b-a)*(B+A*(b+a))/4 := by
      obtain ⟨la,ua,ta,fa⟩:=params a ha
      obtain ⟨lb,ub,tb,fb⟩:=params b hb
      let k:=G b-G a
      have kbig : 32*r<k := by dsimp [k]; linarith only [fa,fb,far]
      have kp : 0<k := by linarith only [kbig,hr]
      have ku : k≤H-L := by dsimp [k]; linarith only [la,ub]
      have endpoint := actualEndpoint Z B A k L (G a) (H-k) hA kp (by norm_num [L]) la
        (by dsimp [k]; linarith only [ub])
      have inc : 2*ε < gap Z B A k (G a) := (certified k kp ku kbig).trans_le endpoint
      apply inc.trans_eq
      unfold gap obs; rw [show G a+k=G b by dsimp [k]; ring,ta,tb]; ring
    intro a b ha hb h
    obtain ⟨qlo,qhi⟩ := abs_le.mp h
    apply abs_le.mpr; constructor
    · by_contra! neg
      have h' := directed b a hb ha (by linarith only [neg])
      nlinarith only [h',qlo]
    · by_contra! pos
      exact not_lt_of_ge qhi (directed a b ha hb pos)

#print axioms oriented
#print axioms inverse
end SACQDecoder

