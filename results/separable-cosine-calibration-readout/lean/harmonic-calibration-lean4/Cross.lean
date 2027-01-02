import Parity
namespace BandCal
noncomputable section

/-- The actual union of a row and column; the common anchor has only one readout. -/
def crossDomain {I : Type*} (a : I) := {s : I×I // s.1=a ∨ s.2=a}

def crossCompatible {I : Type*} (x : I → ℝ) (a : I) (p η : ℝ) (y : crossDomain a → ℝ) : Prop :=
  ∃ c : Cal, ∀ i, |y i - signal p c (x i.val.1,x i.val.2)| ≤ η*c.gain

def crossAmb {I : Type*} (x : I → ℝ) (a : I) (p q η : ℝ) : Prop :=
  ∃ y, crossCompatible x a p η y ∧ crossCompatible x a q η y

theorem weight_gap {p q : ℝ} (hq : 1/2 ≤ q) (hqp : q ≤ p) (s t : Bool) :
    p-q ≤ |wx p s - wx q t| := by
  cases s <;> cases t <;> simp only [wx, Bool.false_eq_true, ↓reduceIte, abs_eq_max_neg, max_def] <;> split_ifs <;> linarith

/-- Dual certificate for independently observed axis spreads: coefficient
magnitudes 2-w-v and w+v sum to 2. -/
theorem two_axis {w v A B γ d : ℝ} (h0 : 0 ≤ w+v) (h2 : w+v ≤ 2) (hγ : 0 ≤ γ)
    (hAB : 0 ≤ A+B) (h1 : γ*|A*w-B*v| ≤ d) (h' : γ*|A*(1-w)-B*(1-v)| ≤ d) :
    γ*|w-v| * (A+B) ≤ 2*d := by
  let X := A*w-B*v
  let Y := A*(1-w)-B*(1-v)
  have H : (w-v)*(A+B)=(2-w-v)*X-(w+v)*Y := by dsimp [X,Y]; ring
  have h := abs_sub_le ((2-w-v)*X) 0 ((w+v)*Y)
  simp only [sub_zero,zero_sub,abs_neg] at h
  rw [←H,abs_mul,abs_of_nonneg hAB,abs_mul,abs_mul,abs_of_nonneg (by linarith : 0 ≤ 2-w-v),
      abs_of_nonneg h0] at h
  have H1 := mul_le_mul_of_nonneg_left h hγ
  have H2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2-w-v)
  have H3 := mul_le_mul_of_nonneg_left h' h0
  dsimp [X,Y] at H1
  linarith

theorem cross_necessary {I : Type*} {x : I → ℝ} (a : I) {γ p q η : ℝ} (hw : Width x γ)
    (hq : 1/2 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) (hη : 0 ≤ η) (ha : crossAmb x a p q η) :
    γ*(p-q)/2 ≤ η := by
  obtain ⟨z,⟨c,hc⟩,⟨k,hk⟩⟩ := ha
  obtain ⟨p0,p1⟩ := wx_mem (by linarith : 0 ≤ p) hp c.swap
  obtain ⟨q0,q1⟩ := wx_mem (by linarith : 0 ≤ q) (hqp.trans hp) k.swap
  have h := (tubes (fun i : crossDomain a => signal p c (x i.val.1,x i.val.2))
    (fun i => signal q k (x i.val.1,x i.val.2))
    (mul_nonneg hη c.gain_pos.le) (mul_nonneg hη k.gain_pos.le)).1 ⟨z,hc,hk⟩
  obtain ⟨i,j,hx⟩ := width_pair hw (mul_nonneg c.gain_pos.le p0)
    (mul_nonneg k.gain_pos.le q0) c.ox k.ox
  obtain ⟨m,n,hy⟩ := width_pair hw (mul_nonneg c.gain_pos.le (sub_nonneg.mpr p1))
    (mul_nonneg k.gain_pos.le (sub_nonneg.mpr q1)) c.oy k.oy
  have hi := (abs_le.mp (h ⟨(i,a), Or.inr rfl⟩)).2
  have lo := (abs_le.mp (h ⟨(j,a), Or.inr rfl⟩)).1
  have hi' := (abs_le.mp (h ⟨(a,m), Or.inl rfl⟩)).2
  have lo' := (abs_le.mp (h ⟨(a,n), Or.inl rfl⟩)).1
  dsimp [signal] at hi lo hi' lo'
  have H := two_axis (w:=wx p c.swap) (v:=wx q k.swap) (A:=c.gain) (B:=k.gain)
    (γ:=γ) (d:=η*(c.gain+k.gain)) (by linarith) (by linarith) hw.nonneg
    (by linarith [c.gain_pos,k.gain_pos]) (by linarith) (by linarith)
  have hg := mul_le_mul_of_nonneg_left (weight_gap hq hqp c.swap k.swap) hw.nonneg
  have HH := mul_le_mul_of_nonneg_right hg (by linarith [c.gain_pos,k.gain_pos] : 0 ≤ c.gain+k.gain)
  apply le_of_mul_le_mul_right (a:=c.gain+k.gain) _ (by linarith [c.gain_pos,k.gain_pos])
  nlinarith

theorem cross_sufficient {I : Type*} {x : I → ℝ} (a : I) {γ p q η : ℝ} (hw : Width x γ)
    (hqp : q ≤ p) (hη : 0 ≤ η) (ha : γ*(p-q)/2 ≤ η) : crossAmb x a p q η := by
  obtain ⟨φ,b,hh⟩ := hw.fit
  let c : Cal := ⟨1,one_pos,-(p-q)*(Real.cos (x a-φ)+b),φ,φ+Real.pi,false⟩
  let k : Cal := ⟨1,one_pos,0,φ,φ+Real.pi,false⟩
  have E (i j : I) : signal p c (x i,x j)-signal q k (x i,x j) =
    (p-q)*(Real.cos (x i-φ)+Real.cos (x j-φ)-Real.cos (x a-φ)-b) := by
    simp [signal,c,k,wx,show x j-(φ+Real.pi)=(x j-φ)-Real.pi by ring]
    ring
  have HE : ∀ i : crossDomain a, |signal p c (x i.val.1,x i.val.2)-signal q k (x i.val.1,x i.val.2)| ≤ η*c.gain+η*k.gain := by
    rintro ⟨⟨i,j⟩,hi|hj⟩ <;> change _ ≤ η*1+η*1
    · change i=a at hi
      subst i
      rw [E,show ∀ l r s : ℝ, l+r-l-s=r-s by intros; ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr hqp)]
      nlinarith [mul_le_mul_of_nonneg_left (hh j) (sub_nonneg.mpr hqp)]
    · change j=a at hj
      subst j
      rw [E,show ∀ l r s : ℝ, l+r-r-s=l-s by intros; ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr hqp)]
      nlinarith [mul_le_mul_of_nonneg_left (hh i) (sub_nonneg.mpr hqp)]
  obtain ⟨z,h1,h2⟩ := (tubes (fun i : crossDomain a => signal p c (x i.val.1,x i.val.2))
      (fun i => signal q k (x i.val.1,x i.val.2)) (mul_nonneg hη c.gain_pos.le) (mul_nonneg hη k.gain_pos.le)).2 HE
  exact ⟨z,⟨c,h1⟩,⟨k,h2⟩⟩

theorem cross_threshold {I : Type*} {x : I → ℝ} (a : I) {γ p q η : ℝ} (hw : Width x γ)
    (hq : 1/2 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) (hη : 0 ≤ η) :
    crossAmb x a p q η ↔ γ*(p-q)/2 ≤ η :=
  ⟨cross_necessary a hw hq hqp hp hη,cross_sufficient a hw hqp hη⟩

/-- A deterministic binary readout exists iff the entire feasible observation
classes are disjoint; no computational efficiency is asserted. -/
theorem classifier {X : Type*} (P Q : X → Prop) :
    (∃ D : X → Bool, (∀ z, P z → D z=true) ∧ (∀ z,Q z → D z=false)) ↔
    ¬ ∃ z, P z ∧ Q z := by
  classical
  constructor
  · rintro ⟨D,h1,h2⟩ ⟨z,hp,hq⟩
    simpa [h1 z hp] using h2 z hq
  · intro h
    exact ⟨fun z => decide (P z), fun z hz => by simp [hz],
      fun z hz => by have hn : ¬ P z := fun hp => h ⟨z,hp,hz⟩; simp [hn]⟩

theorem grid_decoder {I : Type*} {x : I → ℝ} {γ p q η : ℝ} (hw : Width x γ)
    (hq : 1/2 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) (hη : 0 ≤ η) :
    (∃ D : (I×I → ℝ) → Bool, (∀ z, gridCompatible x p η z → D z=true) ∧
      (∀ z, gridCompatible x q η z → D z=false)) ↔ η < γ*thres p q := by
  rw [classifier]; change (¬gridAmb x p q η) ↔ _
  rw [grid_threshold hw hq hqp hp hη, not_le]

theorem cross_decoder {I : Type*} {x : I → ℝ} (a : I) {γ p q η : ℝ} (hw : Width x γ)
    (hq : 1/2 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) (hη : 0 ≤ η) :
    (∃ D : (crossDomain a → ℝ) → Bool, (∀ z, crossCompatible x a p η z → D z=true) ∧
      (∀ z, crossCompatible x a q η z → D z=false)) ↔ η < γ*(p-q)/2 := by
  rw [classifier]; change (¬crossAmb x a p q η) ↔ _
  rw [cross_threshold a hw hq hqp hp hη, not_le]
end
end BandCal
