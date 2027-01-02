import GateGeometry
import FiniteNoiseChord
open SACQHardware QStrip.GateGeometry QStrip.RealSupport
namespace QStrip.Cert
noncomputable section
abbrev b : ℝ := 15/8
abbrev a : ℝ := 3/4
def residual (k t d : ℝ) := k*((b-t)^2-d^2)-2*d

structure Domain where
  M : ℝ
  l : ℝ
  k : ℝ
  e : ℝ
  kp : 0<k
  ep : 0<e
  left : -a<l
  ordered : l<M
  right : M<a
  small : k*(b-a)<1
  eqL : residual k l (l+a)=0
  eqR : residual k M (a-M)=0

theorem left_res (s : Domain) (t : ℝ) :
    residual s.k t (t+a) = (2+2*s.k*(b+a))*(s.l-t) := by
  have e := s.eqL; unfold residual at *; linarith only [e]
theorem right_res (s : Domain) (t : ℝ) :
    residual s.k t (a-t) = (2-2*s.k*(b-a))*(t-s.M) := by
  have e := s.eqR; unfold residual at *; linarith only [e]

theorem res_order (s : Domain) {t d : ℝ} (ht : t<b) (hd : 0≤d) :
    (0≤residual s.k t d ↔ d≤levelwidth (s.k/32) t) ∧
    (residual s.k t d<0 ↔ levelwidth (s.k/32) t<d) := by
  obtain ⟨wp,hs⟩ := levelwidth_spec (show 0<s.k/32 from div_pos s.kp (by norm_num)) ht
  let w := levelwidth (s.k/32) t
  change 16*(s.k/32)*((b-t)^2-w^2)=w at hs
  have eqv : residual s.k t d = (w-d)*(s.k*(w+d)+2) := by
    unfold residual; linear_combination 2*hs
  have wp' : 0<w := wp
  have pos : 0<s.k*(w+d)+2 := by have := s.kp; positivity
  rw [eqv, mul_nonneg_iff_of_pos_right pos]
  constructor
  · exact sub_nonneg
  · rw [←not_le,←not_le, mul_nonneg_iff_of_pos_right pos, sub_nonneg]

theorem source_coverage {n} (s : Domain) (P : Fin n→QStrip.Probe)
    (hf : QStrip.feasible P s.e (s.k/32)) {x : ℝ} (hx : 0<x) (hX : x<s.M-s.l) :
    ∃ i, F s.e s.k (b-s.M+x) ≤ |(P i).resp (s.M-x)| := by
  let t := s.M-x
  have st : s.l<t := by dsimp [t]; linarith
  have tM : t<s.M := by dsimp [t]; linarith
  have low := s.left.trans st; have hi := tM.trans s.right
  have ht : t<b := by linarith only [hi,show a<b by norm_num]
  have lp : 0<2+2*s.k*(b+a) := by have := s.kp; positivity
  have rp : 0<2-2*s.k*(b-a) := by linarith only [s.small]
  have h1 := (res_order s ht (d:=t+a) (by linarith)).2.mp (by rw [left_res]; exact mul_neg_of_pos_of_neg lp (sub_neg.mpr st))
  have h2 := (res_order s ht (d:=a-t) (by linarith)).2.mp (by rw [right_res]; exact mul_neg_of_pos_of_neg rp (sub_neg.mpr tM))
  obtain ⟨i,cover⟩ := true_gate_coverage P s.ep (div_pos s.kp (by norm_num)) hf ht h1 h2
  refine ⟨i,?_⟩; change _ ≤ |(P i).resp t|
  rw [←equal_gate] at cover; simpa only [show 32*(s.k/32)=s.k by ring,show b-t=b-s.M+x by dsimp [t];ring] using cover

def packed (p : QStrip.Probe) (hp : p.Admissible) : SACQTwoRead.Probe :=
  ⟨p.c,p.d,p.e,p.b,p.a,hp⟩

theorem from_coverage {n : ℕ} (s : Domain) (P : Fin n→QStrip.Probe) (hp : ∀i,(P i).Admissible)
    (hc : ∀ x, 0≤x → x≤s.M-s.l → ∃i, F s.e s.k (b-s.M+x) ≤ |(P i).resp (s.M-x)|) :
    QStrip.feasible P s.e (s.k/32) := by
  let U := fun i => packed (P i) (hp i)
  change SACQTwoRead.FiniteNoise.feasibleFor U s.e (s.k/32)
  apply (SACQTwoRead.FiniteNoise.chordCriterion U s.ep.le).2
  intro t ht; let d := SACQTwoRead.FiniteNoise.reach U s.e t
  have dp : 0≤d := SACQTwoRead.FiniteNoise.reach_nonneg U s.ep.le ht
  obtain ⟨il,ir,close⟩ := (SACQTwoRead.FiniteNoise.reach_iff U s.ep.le dp).1 le_rfl
  have db := SACQTwoRead.FiniteNoise.chordPosDen il ir
  change -a≤t ∧ t≤a at ht
  change -a≤t-d ∧ t-d≤a at il
  change -a≤t+d ∧ t+d≤a at ir
  have target : d≤levelwidth (s.k/32) t := by
    have tt : t<b := by linarith only [ht.2,show a<b by norm_num]
    have low : d≤t+a := by linarith only [il.1]
    have high : d≤a-t := by linarith only [ir.2]
    by_cases ll : t≤s.l
    · apply low.trans; apply (res_order s tt (d:=t+a) (by linarith)).1.mp
      rw [left_res]; exact mul_nonneg (by have := s.kp; positivity) (sub_nonneg.mpr ll)
    by_cases rr : s.M≤t
    · apply high.trans; apply (res_order s tt (d:=a-t) (by linarith)).1.mp
      rw [right_res]; exact mul_nonneg (by linarith only [s.small]) (sub_nonneg.mpr rr)
    obtain ⟨i,gi⟩ := hc (s.M-t) (by linarith) (by linarith)
    rw [show b-s.M+(s.M-t)=b-t by ring,show s.M-(s.M-t)=t by ring] at gi
    have Fpos' := Fpos s.ep s.kp (sub_pos.mpr tt)
    have cv := close i; rw [SACQTwoRead.exactSecant,abs_mul,abs_of_nonneg (show 0≤2*d by positivity)] at cv
    change 2*d*|(P i).resp t|≤2*s.e at cv
    have ew : F s.e s.k (b-t)*levelwidth (s.k/32) t=s.e := by
      have pos := (levelwidth_spec (div_pos s.kp (by norm_num : (0:ℝ)<32)) tt).1
      have hg := equal_gate s.e (s.k/32) t
      rw [show 32*(s.k/32)=s.k by ring] at hg
      rw [hg]; unfold gate; field_simp
    by_contra! no
    have := mul_le_mul_of_nonneg_left gi dp
    have := mul_lt_mul_of_pos_right no Fpos'
    nlinarith only [this, mul_le_mul_of_nonneg_left gi dp,cv,ew]
  change d/(16*((b-t)^2-d^2)) ≤ s.k/32
  apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<16) db)).2
  have tt : t<b := by linarith only [ht.2,show a<b by norm_num]
  have h := (res_order s tt dp).1.mpr target
  unfold residual b at h; linarith only [h]

/-- No admissible finite menu can beat the contact radius, because the two
original priors at M±(a−M) have a common closed-noise datum. -/
theorem no_smaller_risk {n : ℕ} (s : Domain) (P : Fin n→QStrip.Probe) (hp : ∀i,(P i).Admissible)
    {u r : ℝ} (hu : |u|≤2/5) (hM : s.M=T u) (hm : 0≤s.M)
    (he : s.e=(a-s.M)*D u) (hf : QStrip.feasible P s.e r) : s.k/32≤r := by
  let d := a-s.M
  have hd : 0<d := sub_pos.mpr s.right
  have hl : I (s.M-d) := by change -a≤s.M-d ∧ s.M-d≤a; constructor <;> dsimp only [d] <;> linarith only [s.right,hm]
  have hr : I (s.M+d) := by constructor <;> dsimp [d] <;> norm_num [a]
  have eql := genuine_menu_chord hf hd.le hl hr (fun i => by
    have vu : |(P i).resp s.M| ≤ D u := hM ▸ (attained_absolute hu).2 ⟨P i,hp i,rfl⟩
    exact he ▸ mul_le_mul_of_nonneg_left vu hd.le)
  have gap := SACQTwoRead.gap s.M d hl hr
  have dd := SACQTwoRead.FiniteNoise.chordPosDen hl hr
  have ident : SACQTwoRead.chord s.M d = s.k/32 := by
    unfold SACQTwoRead.chord; apply (div_eq_iff (mul_ne_zero (by norm_num : (16:ℝ)≠0) dd.ne')).2
    have eq := s.eqR; change s.k*((b-s.M)^2-d^2)-2*d=0 at eq; unfold b at eq; linarith only [eq]
  rw [ident] at gap; linarith only [gap,eql]
end
end QStrip.Cert
