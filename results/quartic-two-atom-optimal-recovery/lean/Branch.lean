import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Project-specific acoustic-free algebraic inverse for the established
two-atom minimax model. This file formalizes the rational branch decision,
not the missing bridge from all priors to the two endpoint chords. -/
noncomputable section
namespace SACQBranch

def U (x : ℝ) := (1+x^2)*(1-3*x^2)
def T (B x : ℝ) := 27*B^3*x^3 + 27*B^2*x^2*(1+x^2)*(1-2*x^2)
    + B*x*(1-3*x^2)*(9*(1-x^6)+2*x^2*(1-6*x^2))
    + (1+x^2)*(1-3*x^2)^2

def P (t : ℝ) := 132489728*t^7 + 42571648*t^6 - 1189426656*t^5
    + 185413000*t^4 + 3421116740*t^3 - 1584701094*t^2
    - 3220032879*t + 2193495633

def Y (y : ℝ) := -19073880 + 15190983*y + 1809416952*y^2
    + 10394558595*y^3 + 23969465240*y^4 + 25158509925*y^5
    + 12134436552*y^6 + 2193495633*y^7

def Bₙ (t : ℝ) := 21*(1-t)
def Bₑ (t : ℝ) := 2*(7-4*t)
def Kₙ (t : ℝ) := 63*(59-6*t-24*t^2)
def Kₑ (t : ℝ) := 20*(7-4*t)*(4*t+3)
def s (t : ℝ) := 40*(21+16*t*(1-t))/(63*(29-16*t*(1-t)))

theorem cofactorPositive (B x : ℝ) (hB : 0≤B) (hx : 0<x) (h : x≤1/3) : 0<T B x := by
  have x2 : x^2≤1/9 := by
    nlinarith only [mul_nonneg (show 0≤1/3-x by linarith) (show 0≤1/3+x by linarith)]
  have x6 : x^6≤1 := by
    have a : x≤1 := by linarith
    have := pow_le_pow_left₀ hx.le a 6
    simpa using this
  have h2 : 0≤1-2*x^2 := by linarith
  have h3 : 0<1-3*x^2 := by linarith
  have h6 : 0≤1-6*x^2 := by linarith
  have hu : 0≤1-x^6 := by linarith
  unfold T
  positivity

theorem branchFactor (B x K : ℝ) (eq : x*K = U x + 3*B*x) :
    x^3*(B*K^3-(K+B)^2) = (B-(x+x^3))*T B x := by
  calc
    _ = B*(x*K)^3-x*(x*K+x*B)^2 := by ring
    _ = _ := by rw [eq]; unfold U T; ring

theorem calibratedPolynomial (t : ℝ) :
    Bₙ t*(Kₙ t)^3*Bₑ t - (Kₙ t*Bₑ t+Bₙ t*Kₑ t)^2*Kₑ t
      = 882*(7-4*t)*P t := by unfold Bₙ Bₑ Kₙ Kₑ P; ring

theorem seventhTransform (t : ℝ) (ht : t≠0) :
    P t=t^7*Y ((1-t)/t) := by unfold P Y; field_simp [ht]; ring

theorem monotoneY (y z : ℝ) (hy : 0≤y) (hyz : y<z) : Y y < Y z := by
  have e2 := pow_le_pow_left₀ hy hyz.le 2
  have e3 := pow_le_pow_left₀ hy hyz.le 3
  have e4 := pow_le_pow_left₀ hy hyz.le 4
  have e5 := pow_le_pow_left₀ hy hyz.le 5
  have e6 := pow_le_pow_left₀ hy hyz.le 6
  have e7 := pow_le_pow_left₀ hy hyz.le 7
  unfold Y; linarith only [hyz,e2,e3,e4,e5,e6,e7]

theorem atMostOneRoot (a b : ℝ) (ha : 0<a) (hb : b≤1) (hab : a<b)
    (hpa : P a=0) : P b < 0 := by
  have bpos:=ha.trans hab
  have ya : 0≤(1-b)/b := div_nonneg (sub_nonneg.mpr hb) bpos.le
  have ylt : (1-b)/b < (1-a)/a := by
    apply (div_lt_div_iff₀ bpos ha).mpr; nlinarith only [hab]
  have my := monotoneY _ _ ya ylt
  have zm : a^7*Y ((1-a)/a)=0 := (seventhTransform a ha.ne').symm.trans hpa
  have z := (mul_eq_zero.mp zm).resolve_left (pow_ne_zero 7 ha.ne')
  rw [z] at my
  rw [seventhTransform b bpos.ne']
  exact mul_neg_of_pos_of_neg (pow_pos bpos 7) my

theorem bracket : 0<P (92609680840303/100000000000000) ∧
    P (92609680840304/100000000000000)<0 := by norm_num [P]

/-- No division is used in the hypotheses: B and K represent their calibrated
    rationals. The nonlinear factorization implies the true sign for every x. -/
theorem compareBranch (t B K x : ℝ) (ht0 : 0≤t) (ht1 : t≤1)
    (hx : 0<x) (hx3 : x≤1/3) (hb : B*Bₑ t=Bₙ t)
    (hk : K*Kₑ t=Kₙ t) (eq : x*K=U x+3*B*x) :
    (0<P t ↔ x+x^3<B) ∧ (P t=0 ↔ B=x+x^3) ∧ (P t<0 ↔ B<x+x^3) := by
  have d : 0<7-4*t := by linarith
  have bd : 0<Bₑ t := by unfold Bₑ; positivity
  have kl : 0<4*t+3 := by linarith
  have kd : 0<Kₑ t := by unfold Kₑ; positivity
  have bn : 0≤Bₙ t := by unfold Bₙ; linarith
  have bpos : 0≤B := by by_contra! h; linarith only [mul_neg_of_neg_of_pos h bd,hb,bn]
  have co := cofactorPositive B x bpos hx hx3
  have pos1 : 0 < (882:ℝ)*(7-4*t)*x^3 := by positivity
  have pos2 : 0 < T B x * (Bₑ t)^2 * (Kₑ t)^3 := by positivity
  have scale : (882*(7-4*t)*x^3)*P t = (B-(x+x^3))*(T B x*(Bₑ t)^2*(Kₑ t)^3) := by
    calc
      _ = x^3*(882*(7-4*t)*P t) := by ring
      _ = _ := by
        rw [← calibratedPolynomial, ←hb, ←hk]
        have fac:=branchFactor B x K eq
        calc
          _ = (x^3*(B*K^3-(K+B)^2))*((Bₑ t)^2*(Kₑ t)^3) := by ring
          _ = _ := by rw [fac]; ring
  constructor
  · constructor
    · intro hp; have a:=mul_pos pos1 hp; rw [scale] at a
      exact sub_pos.mp ((mul_pos_iff_of_pos_right pos2).mp a)
    · intro hv; have a:=mul_pos (sub_pos.mpr hv) pos2; rw [←scale] at a
      exact (mul_pos_iff_of_pos_left pos1).mp a
  constructor
  · constructor
    · intro hp; rw [hp,mul_zero] at scale
      exact sub_eq_zero.mp ((mul_eq_zero.mp scale.symm).resolve_right pos2.ne')
    · intro hv; rw [hv,sub_self,zero_mul] at scale
      exact (mul_eq_zero.mp scale).resolve_left pos1.ne'
  · constructor
    · intro hp; have a:=mul_neg_of_pos_of_neg pos1 hp; rw [scale] at a
      by_contra! hh; exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr hh) pos2.le)) a
    · intro hv; have a:=mul_neg_of_neg_of_pos (sub_neg.mpr hv) pos2; rw [←scale] at a
      by_contra! hh; exact (not_lt_of_ge (mul_nonneg pos1.le hh)) a

#print axioms cofactorPositive
#print axioms branchFactor
#print axioms calibratedPolynomial
#print axioms seventhTransform
#print axioms monotoneY
#print axioms atMostOneRoot
#print axioms bracket
#print axioms compareBranch
/-- With the actual calibrated coefficient ratio 2x = s(t) U(x), no artificial
    free K remains. Preserves strict, equality, and reverse inequalities. -/
theorem trueBranch (t x : ℝ) (ht0 : 0≤t) (ht1 : t≤1)
    (hx : 0<x) (hx3 : x≤1/3) (h : 2*x=s t*U x) :
    (0<P t ↔ x+x^3 < Bₙ t/Bₑ t) ∧
    (P t=0 ↔ Bₙ t/Bₑ t=x+x^3) ∧
    (P t<0 ↔ Bₙ t/Bₑ t<x+x^3) := by
  have d : 0<7-4*t := by linarith
  have k : 0<4*t+3 := by linarith
  have p : 0<21+16*t*(1-t) := by nlinarith only [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  have q : 0<29-16*t*(1-t) := by nlinarith only [sq_nonneg (t-1/2)]
  have bd : 0<Bₑ t := by unfold Bₑ; positivity
  have kd : 0<Kₑ t := by unfold Kₑ; positivity
  have sp : 0<s t := by unfold s; positivity
  have kk : Kₙ t/Kₑ t=2/s t+3*(Bₙ t/Bₑ t) := by
    unfold Kₙ Kₑ Bₙ Bₑ s
    field_simp [d.ne',k.ne',p.ne',q.ne']
    ring_nf
    field_simp [show 7-t*4≠0 by linarith]; ring
  apply compareBranch t (Bₙ t/Bₑ t) (Kₙ t/Kₑ t) x ht0 ht1 hx hx3
  · exact div_mul_cancel₀ _ bd.ne'
  · exact div_mul_cancel₀ _ kd.ne'
  · rw [kk]
    have e : (2*x)/s t=U x := (div_eq_iff sp.ne').mpr (by simpa [mul_comm] using h)
    calc
      _ = (2*x)/s t+3*(Bₙ t/Bₑ t)*x := by ring
      _ = _ := by rw [e]

#print axioms trueBranch

end SACQBranch

