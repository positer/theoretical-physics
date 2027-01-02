import TrueSupport
open SACQHardware
namespace QStrip.GateGeometry
noncomputable section

def F (e k y : ℝ) := (e/k)*(1+Real.sqrt (1+k^2*y^2))/y^2
def test (e k y h : ℝ) := k*y^2*h^2-2*e*h-k*e^2

theorem equal_gate (e r t : ℝ) : F e (32*r) (15/8-t) = gate e r t := by
  unfold gate levelwidth F; simp only [div_div_eq_mul_div,div_mul_eq_div_div, mul_div_assoc]

theorem Fpos {e k y : ℝ} (he : 0<e) (hk : 0<k) (hy : 0<y) : 0<F e k y := by
  unfold F; positivity

theorem Froot {e k y : ℝ} (hk : 0<k) (hy : 0<y) : test e k y (F e k y) = 0 := by
  let s := Real.sqrt (1+k^2*y^2)
  have hs : s^2=1+k^2*y^2 := Real.sq_sqrt (by positivity)
  unfold test F
  change k*y^2*(e/k*(1+s)/y^2)^2-2*e*(e/k*(1+s)/y^2)-k*e^2=0
  field_simp; nlinarith only [congrArg (fun w:ℝ => e^2*w) hs]

theorem sign_factor {e k y h : ℝ} (he : 0<e) (hk : 0<k) (hy : 0<y) (hh : 0≤h) :
    0 < k*y^2*(h+F e k y)-2*e := by
  let s := Real.sqrt (1+k^2*y^2)
  have hs : s^2=1+k^2*y^2 := Real.sq_sqrt (by positivity)
  have hx : 1<s := by nlinarith only [hs,show 0≤s from Real.sqrt_nonneg _,mul_pos (sq_pos_of_pos hk) (sq_pos_of_pos hy)]
  have eq : k*y^2*(h+F e k y)-2*e = k*y^2*h+e*(s-1) := by unfold F; dsimp only [s]; field_simp; ring
  rw [eq]; exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos he (sub_pos.mpr hx))

theorem sign_test {e k y h : ℝ} (he : 0<e) (hk : 0<k) (hy : 0<y) (hh : 0≤h) :
    (F e k y ≤ h ↔ 0 ≤ test e k y h) ∧ (h ≤ F e k y ↔ test e k y h ≤ 0) := by
  have hz := Froot (e:=e) hk hy
  have hf := sign_factor he hk hy hh
  have eq : test e k y h=(h-F e k y)*(k*y^2*(h+F e k y)-2*e) := by
    unfold test at hz ⊢; nlinarith only [hz]
  rw [eq]; constructor <;> constructor
  · exact fun a => mul_nonneg (sub_nonneg.mpr a) hf.le
  · exact fun a => sub_nonneg.mp ((mul_nonneg_iff_of_pos_right hf).mp a)
  · exact fun a => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a) hf.le
  · intro hh0; by_contra! hh1; exact (not_lt_of_ge hh0) (mul_pos (sub_pos.mpr hh1) hf)

/-- Exact homogeneous second-order-cone support at y=z. -/
def dual (k z : ℝ) := 1/Real.sqrt (1+k^2*z^2)
def face (e k z y : ℝ) := (e/k)*((1+dual k z)/y^2+(dual k z*k^2*z)/y)

theorem face_touch {e k z : ℝ} (hk : 0<k) (hz : 0<z) :
    face e k z z = F e k z := by
  let s := Real.sqrt (1+k^2*z^2)
  have hs : s^2=1+k^2*z^2 := Real.sq_sqrt (by positivity)
  have hpos : 0<s := Real.sqrt_pos.mpr (by positivity)
  unfold face F dual
  change e/k*((1+1/s)/z^2+(1/s*k^2*z)/z) = e/k*(1+s)/z^2
  field_simp; nlinarith only [congrArg (fun w:ℝ => e*w) hs]

theorem face_below {e k z y : ℝ} (he : 0<e) (hk : 0<k) (hz : 0<z) (hy : 0<y) :
    face e k z y ≤ F e k y := by
  let s := Real.sqrt (1+k^2*z^2); let t := Real.sqrt (1+k^2*y^2)
  have hs : s^2=1+k^2*z^2 := Real.sq_sqrt (by positivity)
  have ht : t^2=1+k^2*y^2 := Real.sq_sqrt (by positivity)
  have sp : 0<s := Real.sqrt_pos.mpr (by positivity)
  have tp : 0<t := Real.sqrt_pos.mpr (by positivity)
  have prod : (s*t)^2 = (1+k^2*z^2)*(1+k^2*y^2) := by rw [mul_pow,hs,ht]
  have comp : (1+k^2*z*y)^2 ≤ (s*t)^2 := by rw [prod]; nlinarith only [sq_nonneg (k*(z-y))]
  have hc : 1+k^2*z*y ≤ s*t := by nlinarith only [comp,mul_pos sp tp,sq_nonneg (1+k^2*z*y-s*t)]
  unfold face F dual
  change e/k*((1+1/s)/y^2+(1/s*k^2*z)/y) ≤ e/k*(1+t)/y^2
  rw [show e/k*(1+t)/y^2=e/k*((1+t)/y^2) by ring]; apply mul_le_mul_of_nonneg_left _ (div_nonneg he.le hk.le)
  field_simp; linarith only [hc]

theorem inverse_convex {a z b : ℝ} (ha : 0<a) (haz : a≤z) (hzb : z≤b) :
    (b-a)/z ≤ (b-z)/a+(z-a)/b ∧
    (b-a)/z^2 ≤ (b-z)/a^2+(z-a)/b^2 := by
  have hz := ha.trans_le haz; have hb := hz.trans_le hzb
  have core := mul_nonneg (mul_nonneg (sub_nonneg.mpr haz) (sub_nonneg.mpr hzb)) (sub_nonneg.mpr (haz.trans hzb))
  constructor
  · field_simp; nlinarith only [core]
  · field_simp; nlinarith only [mul_nonneg core (show 0≤a*b+a*z+b*z by positivity)]

theorem secant {e k a z b : ℝ} (he : 0<e) (hk : 0<k) (ha : 0<a)
    (haz : a≤z) (hzb : z≤b) :
    (b-a)*F e k z ≤ (b-z)*F e k a+(z-a)*F e k b := by
  have hz := ha.trans_le haz; have hb := hz.trans_le hzb
  rw [← face_touch (e:=e) hk hz]
  have f1 := mul_le_mul_of_nonneg_left (face_below he hk hz ha) (sub_nonneg.mpr hzb)
  have f2 := mul_le_mul_of_nonneg_left (face_below he hk hz hb) (sub_nonneg.mpr haz)
  have iv := inverse_convex ha haz hzb
  have dp : 0≤dual k z := by unfold dual; positivity
  have i1 := mul_le_mul_of_nonneg_left iv.1 (show 0≤(e/k)*(dual k z*k^2*z) by positivity)
  have i2 := mul_le_mul_of_nonneg_left iv.2 (show 0≤(e/k)*(1+dual k z) by positivity)
  unfold face at f1 f2 ⊢
  simp only [div_eq_mul_inv] at i1 i2 f1 f2 ⊢
  linarith only [i1,i2,f1,f2]

end
end QStrip.GateGeometry
