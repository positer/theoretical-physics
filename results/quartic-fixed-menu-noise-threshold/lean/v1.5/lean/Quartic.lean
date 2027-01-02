import RealAdapter
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

open SACQ
noncomputable section
namespace SACQHardware
abbrev Two := Prior ℝ 2
def ok (s : Two) := integral s id = 0 ∧ integral s (·^2) = (1/4 : ℝ)
def tr (s : Two) := s.x 0 + s.x 1
def I (t : ℝ) := -(3/4) ≤ t ∧ t ≤ 3/4
def rfun (t : ℝ) : ℝ := 1/2+1/(30-16*t)
def q (c d e B A x : ℝ) : ℝ := c+d*x+e*x^2+B*x^3+A*x^4
def g (c e B A t : ℝ) : ℝ := c+e/4+B*t/4+A*(1/16+t^2/4)
def hw (c d e B A : ℝ) := ∀ x : ℝ, -1≤x → x≤1 → |q c d e B A x| ≤ 1

private theorem fsum2 (f : Fin 2 → ℝ) : fsum f = f 0+f 1 := by
  change 0+f 0+f 1=f 0+f 1
  rw [zero_add]
private theorem two (s : Two) (f : ℝ → ℝ) : integral s f = s.w 0*f (s.x 0)+s.w 1*f (s.x 1) :=
  fsum2 _
theorem moments (s : Two) (h : ok s) : I (tr s) ∧ integral s (·^3) = tr s/4 ∧
    integral s (·^4)=1/16+(tr s)^2/4 ∧ holdout 2 s = rfun (tr s) := by
  let x := s.x 0
  let y := s.x 1
  let p := s.w 0
  let w := s.w 1
  change _ ∧ _ at h
  have mass : p+w=1 := (fsum2 _).symm.trans s.mass
  have M : p*x+w*y=0 := (two _ _).symm.trans h.1
  have V : p*x^2+w*y^2=1/4 := (two _ _).symm.trans h.2
  have prod : x*y= -(1/4) := by
    calc
      x*y = (x+y)*(p*x+w*y) - (p*x^2+w*y^2) + (1-(p+w))*(x*y) := by ring
      _ = _ := by rw [mass,M,V]; ring
  have M3 : p*x^3+w*y^3 = (x+y)/4 := by
    calc
      _ = (x+y)*(p*x^2+w*y^2) - x*y*(p*x+w*y) := by ring
      _ = _ := by rw [M,V]; ring
  have M4 : p*x^4+w*y^4 = 1/16+(x+y)^2/4 := by
    calc
      _ = (x+y)*(p*x^3+w*y^3) - x*y*(p*x^2+w*y^2) := by ring
      _ = _ := by rw [M3,prod,V]; ring
  obtain ⟨hx1,hx2⟩ := s.loc 0
  obtain ⟨hy1,hy2⟩ := s.loc 1
  change -1 ≤ x at hx1; change x ≤ 1 at hx2
  change -1 ≤ y at hy1; change y ≤ 1 at hy2
  have lo : -(3/4:ℝ)≤x+y := by nlinarith only [prod,mul_nonneg (show 0≤1+x by linarith) (show 0≤1+y by linarith)]
  have hi : x+y≤(3/4:ℝ) := by nlinarith only [prod,mul_nonneg (show 0≤1-x by linarith) (show 0≤1-y by linarith)]
  refine ⟨⟨lo,hi⟩,(two _ _).trans M3,(two _ _).trans M4,?_⟩
  unfold holdout; rw [two]
  change p*(1/(2-x))+w*(1/(2-y))=1/2+1/(30-16*(x+y))
  have prodD : 30-16*(x+y)=8*((2-x)*(2-y)) := by nlinarith only [prod]
  have dx : 2-x ≠ 0 := by linarith
  have dy : 2-y ≠ 0 := by linarith
  calc
    _ = (p*(2-y)+w*(2-x))/((2-x)*(2-y)) := by field_simp [dx,dy]
    _ = (2-(x+y))/((2-x)*(2-y)) := by
      congr 1
      linear_combination (2-x-y)*mass + M
    _ = _ := by
      rw [prodD]
      field_simp [dx,dy]
      nlinarith only [prod]

theorem quarticResponse (s : Two) (h : ok s) (c d e B A : ℝ) :
    integral s (q c d e B A) = g c e B A (tr s) := by
  obtain ⟨_,m3,m4,_⟩ := moments s h
  have mass := (fsum2 _).symm.trans s.mass
  have m1 := (two _ _).symm.trans h.1
  have m2 := (two _ _).symm.trans h.2
  rw [two] at m3 m4
  rw [two]; unfold q g
  simp only [id_eq] at m1
  linear_combination c*mass + d*m1 + e*m2 + B*m3 + A*m4

theorem quarticDifference (s t : Two) (hs : ok s) (ht : ok t) (c d e B A : ℝ) :
    integral t (q c d e B A)-integral s (q c d e B A) =
      (tr t-tr s)*(B+A*(tr t+tr s))/4 := by
  rw [quarticResponse t ht,quarticResponse s hs]; unfold g; ring

theorem traceParameter (b τ : ℝ) (hb : 0 < b)
    (hl : b^2-1 ≤ τ) (hr : τ ≤ 1-b^2) :
    ∃ u : ℝ, b^2 ≤ u ∧ u ≤ 1 ∧ -u+b^2/u = τ := by
  let D := Real.sqrt (τ^2+4*b^2)
  let u := (D-τ)/2
  let v := (D+τ)/2
  have hsq : τ^2 < τ^2+4*b^2 := by nlinarith [sq_pos_of_pos hb]
  have dsq : D^2 = τ^2+4*b^2 := Real.sq_sqrt (by positivity)
  have hp : 0<u := by dsimp [u]; linarith [show τ<D from Real.lt_sqrt_of_sq_lt hsq]
  have hq : 0<v := by dsimp [v]; linarith [show -D<τ from Real.neg_sqrt_lt_of_sq_lt hsq]
  have prod : u*v=b^2 := by dsimp [u,v]; nlinarith only [dsq]
  have tr : -u+v=τ := by dsimp [u,v]; ring
  have ub : u≤1 := by
    by_contra! h
    nlinarith only [prod,tr,hl,h,mul_nonneg (sub_nonneg.mpr h.le) hq.le]
  have vb : v≤1 := by
    by_contra! h
    nlinarith only [prod,tr,hr,h,mul_nonneg (sub_nonneg.mpr h.le) hp.le]
  have divv : b^2/u=v := (div_eq_iff hp.ne').mpr (by linarith [mul_comm v u])
  exact ⟨u, by nlinarith only [prod,mul_nonneg hp.le (sub_nonneg.mpr vb)], ub, by rw [divv,tr]⟩

theorem realize (t : ℝ) (hi : I t) : ∃ s : Two, ok s ∧ tr s=t := by
  obtain ⟨hl,hr⟩ := hi
  obtain ⟨u,h1,h2,trEq⟩ := traceParameter (1/2) t (by norm_num) (by linarith) (by linarith)
  let v := (1/2:ℝ)^2/u
  have hu : 0<u := by linarith
  have hv : 0<v := by dsimp [v]; positivity
  have hv' : v≤1 := by dsimp [v]; apply (div_le_one hu).mpr h1
  have D : u+v ≠ 0 := (add_pos hu hv).ne'
  have uv : u*v=(1/2:ℝ)^2 := by dsimp [v]; field_simp
  let s : Two := {
    x := fun i => if i=0 then -u else v
    w := fun i => if i=0 then v/(u+v) else u/(u+v)
    loc := by intro i; split <;> constructor <;> linarith
    pos := by intro i; split <;> positivity
    mass := by rw [fsum2]; simp; field_simp; ring }
  refine ⟨s,⟨?_,?_⟩,?_⟩
  · rw [two]; simp [s]; field_simp; ring
  · rw [two]; simp [s]
    calc
      _ = u*v := by field_simp
      _ = _ := by rw [uv]; norm_num
  · simpa [s,tr,v] using trEq

theorem quarticCurve (c d e B A z w : ℝ) :
    (∃ s : Two, ok s ∧ integral s (q c d e B A)=z ∧ holdout 2 s=w) ↔
    ∃ t : ℝ, I t ∧ g c e B A t=z ∧ rfun t=w := by
  constructor
  · rintro ⟨s,hs,hz,hw'⟩
    obtain ⟨hI,_,_,hF⟩ := moments s hs
    exact ⟨tr s,hI,(quarticResponse s hs c d e B A).symm.trans hz,hF.symm.trans hw'⟩
  · rintro ⟨t,ht,rfl,rfl⟩
    obtain ⟨s,hs,ht'⟩ := realize t ht
    exact ⟨s,hs,ht' ▸ quarticResponse s hs c d e B A, ht' ▸ (moments s hs).2.2.2⟩

/-- Exact reduction for all estimators, actual priors and bounded readout noise.
All degree-at-most-four polynomials, not just asymptotically optimized directions. -/
theorem quarticRisk (c d e B A ε r : ℝ) (_he : 0≤ε) :
    (∃ f : ℝ→ℝ, ∀ s : Two, ok s → ∀ y : ℝ,
      |y-integral s (q c d e B A)|≤ε → |f y-holdout 2 s|≤r) ↔
    ∀ t v : ℝ, I t → I v → |(v-t)*(B+A*(v+t))/4|≤2*ε →
      |rfun v-rfun t|≤2*r := by
  have sub (t v : ℝ) : g c e B A v-g c e B A t=(v-t)*(B+A*(v+t))/4 := by
    unfold g; ring
  constructor
  · rintro ⟨f,hf⟩ t v ht hv hh
    rw [←sub] at hh
    obtain ⟨s,hs,st⟩ := realize t ht
    obtain ⟨u,hu,uv⟩ := realize v hv
    let y := (g c e B A v+g c e B A t)/2
    have ad := abs_le.mp hh
    have h1 := hf s hs y (by rw [quarticResponse s hs,st]; apply abs_le.mpr; dsimp [y]; constructor <;> linarith)
    have h2 := hf u hu y (by rw [quarticResponse u hu,uv]; apply abs_le.mpr; dsimp [y]; constructor <;> linarith)
    rw [(moments s hs).2.2.2,st] at h1
    rw [(moments u hu).2.2.2,uv] at h2
    obtain ⟨l1,h1'⟩ := abs_le.mp h1
    obtain ⟨l2,h2'⟩ := abs_le.mp h2
    apply abs_le.mpr; constructor <;> linarith
  · intro hp
    let obs (t y : ℝ) := I t ∧ |y-g c e B A t|≤ε
    obtain ⟨f,hf⟩ := (SACQ.fiberCriterion 0 (fun h k => le_trans h k) realHasLubs obs
      (fun t => rfun t-r) (fun t => rfun t+r)).mpr (by
        rintro t v y ⟨ht,hy⟩ ⟨hv,hz⟩
        obtain ⟨a,b⟩ := abs_le.mp hy
        obtain ⟨cc,dd⟩ := abs_le.mp hz
        have pair := hp t v ht hv (by rw [←sub]; apply abs_le.mpr; constructor <;> linarith)
        obtain ⟨lb,ub⟩ := abs_le.mp pair
        linarith)
    refine ⟨f,?_⟩
    intro s hs y hy
    obtain ⟨hI,_,_,hF⟩ := moments s hs
    rw [quarticResponse s hs] at hy
    obtain ⟨lb,ub⟩ := hf (tr s) y ⟨hI,hy⟩
    rw [hF]; apply abs_le.mpr; constructor <;> linarith

theorem hardwareRisk (ε r : ℝ) (_he : 0≤ε) :
    (∃ c d e B A : ℝ, hw c d e B A ∧
      ∃ f : ℝ→ℝ, ∀ s : Two, ok s → ∀ y : ℝ,
       |y-integral s (q c d e B A)|≤ε → |f y-holdout 2 s|≤r) ↔
    ∃ c d e B A : ℝ, hw c d e B A ∧
      ∀ t v : ℝ, I t → I v → |(v-t)*(B+A*(v+t))/4|≤2*ε →
       |rfun v-rfun t|≤2*r := by
  simp_rw [quarticRisk _ _ _ _ _ ε r _he]

/-- The rational conditions encode equal endpoint linearized rates and equal
readout gaps of the two pole-target half-range chords, respectively. -/
theorem balances (s : ℝ) :
    ((1-3*s/2)*(21/8)^2=(1+3*s/2)*(9/8)^2 ↔ s=40/87) ∧
    ((21/20)*(1-9*s/20)=(9/20)*(1+21*s/20) ↔ s=40/63) := by
  constructor <;> constructor <;> intro h <;> linarith

theorem targetChords :
    rfun (3/10)-rfun (-(3/4))=1/63 ∧ rfun (3/4)-rfun (3/10)=1/63 := by
  norm_num [rfun]

#print axioms moments
#print axioms quarticResponse
#print axioms quarticDifference
#print axioms realize
#print axioms quarticCurve
#print axioms quarticRisk
#print axioms hardwareRisk
#print axioms balances
#print axioms targetChords
end SACQHardware
