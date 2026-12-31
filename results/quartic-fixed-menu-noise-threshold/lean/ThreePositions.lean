import Neighborhood
open Filter Set
open scoped Topology
noncomputable section
open SACQHardware SACQClosed SACQBranch SACQOuter SACQChord SACQActual
namespace SACQTwoRead.FiniteNoise.Lower

abbrev obsGap := SACQChord.gap
def k0 (t : ℝ) := 32*t/63
def mid (k : ℝ) := (L+H-k)/2
def gplot (v k g : ℝ) := obsGap Z (zB v) (zA v) k g

theorem edgeEval {t : ℝ} (tl : 0<t) (tu : t<1) (v : ℝ) :
    gplot v (k0 t) L = ell t*ev v ((ell t-3/2)/2) ∧
    gplot v (k0 t) (H-k0 t) = rho t*ev v ((3/2-rho t)/2) := by
  have p : 0<3+4*t := by linarith
  have m : 0<7-4*t := by linarith
  have r1 : L+k0 t=8*(3+4*t)/63 := by unfold L k0; ring
  have r2 : H-k0 t=8*(7-4*t)/63 := by unfold H k0; ring
  have lo : tau Z L= -(3/4:ℝ) := by norm_num [tau,Z,L]
  have hi : tau Z H= (3/4:ℝ) := by norm_num [tau,Z,H]
  have le1 : tau Z (L+k0 t)= -(3/4:ℝ)+ell t := by
    rw [r1]; unfold tau Z ell
    generalize he : 3+4*t=w at p ⊢
    field_simp [p.ne']; rw [←he]; ring
  have le2 : tau Z (H-k0 t)= (3/4:ℝ)-rho t := by
    rw [r2]; unfold tau Z rho
    generalize he : 7-4*t=w at m ⊢
    field_simp [m.ne']; rw [←he]; ring
  unfold gplot obsGap SACQChord.gap ev
  rw [sub_add_cancel,lo,hi,le1,le2]; unfold obs
  constructor <;> ring

theorem lowDesign {t : ℝ} (ht : 0<t) (tu : t<1) (hp : 0<P t) :
    ∃ x : ℝ, 0<x ∧ x<1/3 ∧ W x<3/2-rho t ∧
    M t=gplot x (k0 t) L ∧ M t=gplot x (k0 t) (H-k0 t) ∧ 3*zA x/2<zB x := by
  obtain ⟨x,v,ix,eq,v0,vx,br,major,_gate⟩ := optimalDesign ht tu
  have vu := vx.trans ix.2
  have upper (w : V) : margin (zB w) (zA w) t≤margin (zB v) (zA v) t :=
    major _ _ _ _ _ (zContinuousHardware w w.2.1 (zvalid w.2.1 w.2.2).1)
  have max' : IsGreatest (S t) (margin (zB v) (zA v) t) :=
    ⟨⟨(⟨v,v0,vu⟩ : V),rfl⟩, by rintro y ⟨w,rfl⟩; exact upper w⟩
  have exactM : M t=margin (zB v) (zA v) t := max'.csSup_eq
  obtain ⟨_,_,_,_,_,sp,su,eqw⟩ := widths ht tu
  have bd : Bₙ t/Bₑ t=3/2-rho t := by
    unfold Bₙ Bₑ rho
    have h : 7-4*t≠0 := by linarith
    field_simp [h]; ring_nf; field_simp [show 7-t*4≠0 by linarith]; ring
  have pos := (trueBranch t x ht.le tu.le ix.1 ix.2 eq).1.mp hp
  rw [bd] at pos
  have veq : v=x := by
    rcases br with ⟨_,e⟩|⟨h,_⟩
    · exact e
    · exact (not_lt_of_ge pos.le h).elim
  subst v
  have strict := (SACQOuter.slope ix.1 ix.2 eq v0 vx sp su).2.2
  have xlt : x<1/3 := by
    have ul : U x≤1 := by unfold U; nlinarith only [sq_nonneg x,sq_nonneg (x^2)]
    linarith only [eq,mul_le_mul_of_nonneg_left ul sp.le,su]
  have dif := objectiveDifference t (zB x) (zA x)
  have zero : (ell t-rho t)*zB x-Dn t*zA x=0 := by rw [eqw,slopeExact eq]; ring
  rw [zero] at dif
  have E : Cl t (zB x) (zA x)=Cr t (zB x) (zA x) := by linarith only [dif]
  rw [repr,E,min_self] at exactM
  obtain ⟨e1,e2⟩ := edgeEval ht tu x
  exact ⟨x,ix.1,xlt,pos,by rw [e1,exactM,←E]; unfold Cl ev; ring,
    by rw [e2,exactM]; unfold Cr ev; ring,strict⟩

theorem betaCont {x : ℝ} (xx : zc x ≠ 0) : ContinuousAt zB x ∧ ContinuousAt zA x := by
  have hc : Continuous zc := by unfold zc; fun_prop
  have h3 : Continuous z3 := by unfold z3; fun_prop
  have h4 : Continuous z4 := by unfold z4; fun_prop
  exact ⟨h3.continuousAt.div hc.continuousAt xx,h4.continuousAt.div hc.continuousAt xx⟩

theorem centerCont {x : ℝ} (xx : zc x ≠ 0) (k g : ℝ) :
    ContinuousAt (fun v => gplot v k g) x := by
  obtain ⟨B,A⟩ := betaCont xx
  unfold gplot obsGap SACQChord.gap obs; fun_prop

theorem fourStrict {t : ℝ} (ht : 0<t) (tu : t<1) (hp : 0<P t) :
    ∃ a b : ℝ, 0<a ∧ a<1/3 ∧ 0<b ∧ b<1/3 ∧ a<b ∧
    3*zA a/2<zB a ∧ 3*zA b/2<zB b ∧
    M t<gplot a (k0 t) L ∧ M t<gplot a (k0 t) (mid (k0 t)) ∧
    M t<gplot b (k0 t) (mid (k0 t)) ∧ M t<gplot b (k0 t) (H-k0 t) := by
  obtain ⟨x,xl,xu,w,ml,mr,mon⟩ := lowDesign ht tu hp
  obtain ⟨elp,elu,rp,_,_,_,_,_⟩ := widths ht tu
  have kp : 0<k0 t := by unfold k0; positivity
  have ku : k0 t<H-L := by unfold k0 H L; linarith
  have ll : L<mid (k0 t) := by unfold mid; linarith
  have rr : mid (k0 t)<H-k0 t := by unfold mid; linarith
  have ax : 0<zA x := by
    unfold zA z4; exact div_pos (by positivity) (zvalid xl.le xu.le).2.1
  have hi := strictInteriorChord ax kp (by norm_num [L] : 0<L) ll rr (ml.symm.trans mr)
  change gplot x (k0 t) L< gplot x (k0 t) (mid (k0 t)) at hi
  rw [←ml] at hi
  have nz := (zvalid xl.le xu.le).2.1.ne'
  obtain ⟨cB,cA⟩ := betaCont nz
  have ct : Continuous ZLocal.T := by unfold ZLocal.T; fun_prop
  have boundsN : ∀ᶠ v in 𝓝 x, v∈Ioo (0:ℝ) (1/3) := Ioo_mem_nhds xl xu
  have incN : ∀ᶠ v in 𝓝 x, 3*zA v/2<zB v :=
    (show ContinuousAt (fun v => 3*zA v/2) x by fun_prop).eventually_lt cB mon
  have midN : ∀ᶠ v in 𝓝 x, M t<gplot v (k0 t) (mid (k0 t)) :=
    continuousAt_const.eventually_lt (centerCont nz _ _) hi
  have rightN : ∀ᶠ v in 𝓝 x, ZLocal.T v<(3/2-rho t)/2 :=
    ct.continuousAt.eventually_lt continuousAt_const (show ZLocal.T x<(3/2-rho t)/2 by
      unfold ZLocal.T; unfold W at w; linarith)
  have allN := boundsN.and (incN.and (midN.and rightN))
  obtain ⟨⟨a,ax',⟨al,au⟩,am,ac,ar⟩, ⟨b,bx,⟨bl,bu⟩,bm,bc,br⟩⟩ := bothNear allN
  refine ⟨a,b,al,au,bl,bu,ax'.trans bx,am,bm,?_,ac,bc,?_⟩
  · rw [ml,(edgeEval ht tu x).1,(edgeEval ht tu a).1]
    apply mul_lt_mul_of_pos_left _ elp
    apply gains xl.le (by linarith) al.le (by linarith) (Or.inl ⟨ax',?_⟩)
    have z : 0≤ZLocal.T a := by unfold ZLocal.T; positivity
    linarith
  · rw [mr,(edgeEval ht tu x).2,(edgeEval ht tu b).2]
    exact mul_lt_mul_of_pos_left (gains xl.le (by linarith) bl.le (by linarith) (Or.inr ⟨bx,br⟩)) rp

#print axioms fourStrict
end SACQTwoRead.FiniteNoise.Lower
