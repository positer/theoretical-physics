import Model
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
namespace BandCal
noncomputable section

/-- Exact directional half-width of a 1-dimensional angular sensor. First
clause attains the guaranteed spread for every orientation; second provides
one worst orientation with a centered range of radius γ. -/
structure Width {I : Type*} (x : I → ℝ) (γ : ℝ) : Prop where
  nonneg : 0 ≤ γ
  spread : ∀ a : ℝ, ∃ i j : I, 2*γ ≤ Real.cos (x i-a) - Real.cos (x j-a)
  fit : ∃ a b : ℝ, ∀ i : I, |Real.cos (x i-a) - b| ≤ γ

def gridCompatible {I : Type*} (x : I → ℝ) (p η : ℝ) (y : I × I → ℝ) : Prop :=
  ∃ c : Cal, ∀ i, |y i - signal p c (x i.1,x i.2)| ≤ η*c.gain

def gridAmb {I : Type*} (x : I → ℝ) (p q η : ℝ) : Prop :=
  ∃ y, gridCompatible x p η y ∧ gridCompatible x q η y

/-- Subtraction of two independently phase-shifted cosine signals is a
*genuine* sinusoid with amplitude at least their amplitude difference. -/
theorem sinusoid {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u v : ℝ) :
    ∃ r φ : ℝ, |a-b| ≤ r ∧ ∀ t,
    a*Real.cos (t-u)-b*Real.cos (t-v) = r*Real.cos (t-φ) := by
  let z : ℂ := ⟨a*Real.cos u-b*Real.cos v,a*Real.sin u-b*Real.sin v⟩
  have hc := Complex.norm_mul_cos_arg z
  have hs := Complex.norm_mul_sin_arg z
  change ‖z‖ * Real.cos (Complex.arg z) = a*Real.cos u-b*Real.cos v at hc
  change ‖z‖ * Real.sin (Complex.arg z) = a*Real.sin u-b*Real.sin v at hs
  have H : ∀ t, a*Real.cos (t-u)-b*Real.cos (t-v) = ‖z‖*Real.cos (t-Complex.arg z) := by
    intro t
    simp only [Real.cos_sub]
    linear_combination -(Real.cos t)*hc - (Real.sin t)*hs
  refine ⟨‖z‖,Complex.arg z,?_,H⟩
  obtain ⟨t,ht⟩ := one_angle ha hb u v
  rw [H] at ht
  exact ht.trans (le_trans (mul_le_mul_of_nonneg_left (Real.cos_le_one _) (norm_nonneg z)) (by simp))

theorem width_pair {I : Type*} {x : I → ℝ} {γ a b : ℝ} (h : Width x γ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (u v : ℝ) :
    ∃ i j : I, 2*γ*|a-b| ≤ (a*Real.cos (x i-u)-b*Real.cos (x i-v)) -
    (a*Real.cos (x j-u)-b*Real.cos (x j-v)) := by
  obtain ⟨r,φ,hr,H⟩ := sinusoid ha hb u v
  obtain ⟨i,j,hij⟩ := h.spread φ
  refine ⟨i,j,?_⟩
  rw [H,H,←mul_sub]
  have h1 := mul_le_mul_of_nonneg_left hr (by linarith [h.nonneg] : 0 ≤ 2*γ)
  have h2 := mul_le_mul_of_nonneg_left hij ((abs_nonneg _).trans hr)
  linarith

theorem grid_necessary {I : Type*} {x : I → ℝ} {γ p q η : ℝ} (hw : Width x γ)
    (hq : 1/2 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) (hη : 0 ≤ η) (ha : gridAmb x p q η) :
    γ*thres p q ≤ η := by
  obtain ⟨z,⟨c,hc⟩,⟨k,hk⟩⟩ := ha
  obtain ⟨p0,p1⟩ := wx_mem (by linarith : 0 ≤ p) hp c.swap
  obtain ⟨q0,q1⟩ := wx_mem (by linarith : 0 ≤ q) (hqp.trans hp) k.swap
  have h := (tubes (fun i : I×I => signal p c (x i.1,x i.2)) (fun i => signal q k (x i.1,x i.2))
    (mul_nonneg hη c.gain_pos.le) (mul_nonneg hη k.gain_pos.le)).1 ⟨z,hc,hk⟩
  obtain ⟨i,j,hx⟩ := width_pair hw (mul_nonneg c.gain_pos.le p0)
    (mul_nonneg k.gain_pos.le q0) c.ox k.ox
  obtain ⟨m,n,hy⟩ := width_pair hw (mul_nonneg c.gain_pos.le (sub_nonneg.mpr p1))
    (mul_nonneg k.gain_pos.le (sub_nonneg.mpr q1)) c.oy k.oy
  have hi := (abs_le.mp (h (i,m))).2
  have lo := (abs_le.mp (h (j,n))).1
  dsimp [signal] at hi lo
  have hA : γ*(|c.gain*wx p c.swap-k.gain*wx q k.swap| +
      |c.gain*(1-wx p c.swap)-k.gain*(1-wx q k.swap)|) ≤ η*(c.gain+k.gain) := by linarith
  have hS := mul_le_mul_of_nonneg_left (sorted_cost (hq.trans hqp) hq c k) hw.nonneg
  have hL := sum_bound (A:=c.gain) (B:=k.gain) (by linarith : 1 ≤ p+q) hp (hqp.trans hp)
  have t1 := mul_le_mul_of_nonneg_left hL hw.nonneg
  have t2 := mul_le_mul_of_nonneg_left (hS.trans hA) (by linarith : 0 ≤ p+q)
  rw [thres, ← mul_div_assoc]
  apply (div_le_iff₀ (by linarith : 0 < p+q)).2
  apply le_of_mul_le_mul_right (a:=c.gain+k.gain) _ (by linarith [c.gain_pos,k.gain_pos])
  nlinarith

theorem grid_sufficient {I : Type*} {x : I → ℝ} {γ p q η : ℝ} (hw : Width x γ)
    (hq : 1/2 ≤ q) (hqp : q ≤ p) (hη : 0 ≤ η) (ha : γ*thres p q ≤ η) :
    gridAmb x p q η := by
  obtain ⟨φ,b,hh⟩ := hw.fit
  let c : Cal := ⟨q,by linarith,(p-q)*b,0,φ,false⟩
  let k : Cal := ⟨p,by linarith,0,0,φ,false⟩
  rw [thres,← mul_div_assoc] at ha
  have hL := (div_le_iff₀ (by linarith : 0<p+q)).1 ha
  have hh' : ∀ i : I×I, |signal p c (x i.1,x i.2) - signal q k (x i.1,x i.2)| ≤ η*c.gain+η*k.gain := by
    intro i
    have E : signal p c (x i.1,x i.2) - signal q k (x i.1,x i.2) =
        (q-p)*(Real.cos (x i.2-φ)-b) := by simp [c,k,signal,wx]; ring
    rw [E, abs_mul,abs_of_nonpos (by linarith : q-p ≤ 0)]
    change _ ≤ η*q+η*p
    nlinarith [mul_le_mul_of_nonneg_left (hh i.2) (sub_nonneg.mpr hqp)]
  obtain ⟨z,h1,h2⟩ := (tubes (fun i : I×I => signal p c (x i.1,x i.2))
      (fun i => signal q k (x i.1,x i.2)) (mul_nonneg hη c.gain_pos.le) (mul_nonneg hη k.gain_pos.le)).2 hh'
  exact ⟨z,⟨c,h1⟩,⟨k,h2⟩⟩

theorem grid_threshold {I : Type*} {x : I → ℝ} {γ p q η : ℝ} (hw : Width x γ)
    (hq : 1/2 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) (hη : 0 ≤ η) :
    gridAmb x p q η ↔ γ*thres p q ≤ η :=
  ⟨grid_necessary hw hq hqp hp hη,grid_sufficient hw hq hqp hη⟩

end
end BandCal
