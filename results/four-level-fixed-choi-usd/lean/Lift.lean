import D4
namespace Nielsen.Witness
open Matrix
open scoped Matrix
/-- Offdiagonal entries are the oriented cycle 01,12,20. -/
noncomputable def disc (a b c : ℝ) := 1+2*a*b*c-a^2-b^2-c^2
def Good (a b c : ℝ) : Prop := 0<1-a^2 ∧ 0<disc a b c

theorem gram3 (a b c : ℝ) (h : Good a b c) :
 ∃ u v w : Triple,
  dot u u=1 ∧ dot v v=1 ∧ dot w w=1 ∧ dot u v=a ∧ dot v w=b ∧ dot w u=c := by
  let s:=Real.sqrt (1-a^2)
  let t:=Real.sqrt (disc a b c)
  have hs : s≠0 := ne_of_gt (Real.sqrt_pos.2 h.1)
  have hs2 : s^2=1-a^2 := Real.sq_sqrt h.1.le
  have ht2 : t^2=disc a b c := Real.sq_sqrt h.2.le
  refine ⟨⟨1,0,0⟩,⟨a,s,0⟩,⟨c,(b-a*c)/s,t/s⟩,?_,?_,?_,?_,?_,?_⟩
  · norm_num [dot]
  · simp only [dot,mul_zero,add_zero];nlinarith [hs2]
  · change c*c+((b-a*c)/s)*((b-a*c)/s)+(t/s)*(t/s)=1
    calc _ = (c^2*s^2+(b-a*c)^2+t^2)/s^2 := by field_simp
         _ = 1 := by
           rw [div_eq_iff (pow_ne_zero _ hs),hs2,ht2]; unfold disc;ring
  · simp [dot]
  · simp [dot];field_simp;ring
  · simp [dot]

noncomputable def mPlus (s g : ℂ) := g.re/s.re+g.im/s.im
noncomputable def mMinus (s g : ℂ) := g.re/s.re-g.im/s.im
def notAxis (s:ℂ) : Prop := s.re≠0 ∧ s.im≠0
/-- The complete conditional construction: both strict real determinant tests suffice
to produce three physical unitary gates for the prescribed three complex overlaps. -/
theorem lifted (p q t a b c : ℂ)
 (hp:star p*p=1) (hq:star q*q=1) (ht:star t*t=1)
 (ep:notAxis (star p*q)) (eq:notAxis (star q*t)) (et:notAxis (star t*p))
 (gp:Good (mPlus (star p*q) a) (mPlus (star q*t) b) (mPlus (star t*p) c))
 (gm:Good (mMinus (star p*q) a) (mMinus (star q*t) b) (mMinus (star t*p) c)) :
 ∃ A B C:Gate4, Aᴴ*A=1 ∧ Bᴴ*B=1 ∧ Cᴴ*C=1 ∧
  (∑ i, star (choi4 A i)*choi4 B i)=a ∧ (∑ i, star (choi4 B i)*choi4 C i)=b ∧
  (∑ i, star (choi4 C i)*choi4 A i)=c := by
  obtain ⟨u,v,w,hu,hv,hw,uv,vw,wu⟩:=gram3 _ _ _ gp
  obtain ⟨u',v',w',hu',hv',hw',uv',vw',wu'⟩:=gram3 _ _ _ gm
  refine ⟨gate p u u', gate q v v', gate t w w',gate_unit _ _ _ hp hu hu',
    gate_unit _ _ _ hq hv hv',gate_unit _ _ _ ht hw hw',?_,?_,?_⟩
  · rw [choi4_trace];exact gate_entry _ _ _ _ _ _ _ ep.1 ep.2 uv uv'
  · rw [choi4_trace];exact gate_entry _ _ _ _ _ _ _ eq.1 eq.2 vw vw'
  · rw [choi4_trace];exact gate_entry _ _ _ _ _ _ _ et.1 et.2 wu wu'

#print axioms gram3
#print axioms lifted
end Nielsen.Witness
