import ThreePositions
noncomputable section
open Filter Set SACQ SACQHardware SACQClosed SACQBranch SACQOuter SACQChord SACQActual SACQGate
open scoped Topology
namespace SACQTwoRead.FiniteNoise.Lower

def two (p q : Probe) (i : Bool) : Probe := if i then q else p

set_option maxHeartbeats 500000 in
theorem widthAt {k : ℝ} (kp : 0<k) (ku : k<H-L) (v : ℝ) :
    ContinuousAt (fun u => gplot v u L) k ∧ ContinuousAt (fun u => gplot v u (mid u)) k ∧
    ContinuousAt (fun u => gplot v u (H-u)) k := by
  have l : 0<L := by norm_num [L]
  have p : 0<H := by norm_num [H]
  have h : 0<H-k := by linarith
  have m : 0<mid k := by unfold mid; linarith
  have midC : Continuous mid := by unfold mid; fun_prop
  have z1 : L+k≠0 := ne_of_gt (by positivity)
  have z2 : mid k+k≠0 := ne_of_gt (by positivity)
  have z3 : H-k+k≠0 := ne_of_gt (by linarith)
  let F (u : ℝ) := obs (zB v) (zA v) (tau Z u)
  have cont (u : ℝ) (nz : u≠0) : ContinuousAt F u := by
    have a : ContinuousAt (fun y : ℝ => (1:ℝ)/y) u := continuousAt_const.div continuousAt_id nz
    have b : ContinuousAt (fun y : ℝ => Z-1/y) u := continuousAt_const.sub a
    exact ((continuousAt_const.mul b).add (continuousAt_const.mul (b.pow 2))).div_const 4
  change ContinuousAt (fun u => F (L+u)-F L) k ∧
    ContinuousAt (fun u => F (mid u+u)-F (mid u)) k ∧
    ContinuousAt (fun u => F (H-u+u)-F (H-u)) k
  have hL : ContinuousAt (fun u : ℝ => L+u) k := continuousAt_const.add continuousAt_id
  have midA : ContinuousAt mid k := midC.continuousAt
  have hM : ContinuousAt (fun u : ℝ => mid u+u) k := midA.add continuousAt_id
  have hH : ContinuousAt (fun u : ℝ => H-u) k := continuousAt_const.sub continuousAt_id
  have fL : ContinuousAt (fun u : ℝ => F (L+u)) k := (cont (L+k) z1).comp hL
  have fM : ContinuousAt (fun u : ℝ => F (mid u+u)) k := ContinuousAt.comp (f := fun u : ℝ => mid u+u) (g := F) (x := k) (cont (mid k+k) z2) hM
  have fMb : ContinuousAt (fun u : ℝ => F (mid u)) k := (cont (mid k) m.ne').comp midA
  have fH : ContinuousAt (fun u : ℝ => F (H-u)) k := (cont (H-k) h.ne').comp hH
  refine ⟨fL.sub continuousAt_const,fM.sub fMb,?_⟩
  simp only [sub_add_cancel]
  exact continuousAt_const.sub fH

theorem slightlyShorter {t : ℝ} (ht : 0<t) (tu : t<1) (hp : 0<P t) :
    ∃ k a b : ℝ, 0<k ∧ k<k0 t ∧ 0<a ∧ a<1/3 ∧ 0<b ∧ b<1/3 ∧ a<b ∧
    3*zA a/2<zB a ∧ 3*zA b/2<zB b ∧
    M t<gplot a k L ∧ M t<gplot a k (mid k) ∧
    M t<gplot b k (mid k) ∧ M t<gplot b k (H-k) := by
  obtain ⟨a,b,al,au,bl,bu,ab,ma,mb,z1,z2,z3,z4⟩ := fourStrict ht tu hp
  have kp : 0<k0 t := by unfold k0; positivity
  have ku : k0 t<H-L := by unfold k0 H L; linarith
  obtain ⟨f1,f2,_⟩ := widthAt kp ku a
  obtain ⟨_,f3,f4⟩ := widthAt kp ku b
  have n1 := continuousAt_const.eventually_lt f1 z1
  have n2 := continuousAt_const.eventually_lt f2 z2
  have n3 := continuousAt_const.eventually_lt f3 z3
  have n4 := continuousAt_const.eventually_lt f4 z4
  have nk : ∀ᶠ u in 𝓝 (k0 t), 0<u := Ioi_mem_nhds kp
  obtain ⟨k,kk,zk,za,zb,zc',zd⟩ := (bothNear (nk.and (n1.and (n2.and (n3.and n4))))).1
  exact ⟨k,a,b,zk,kk,al,au,bl,bu,ab,ma,mb,za,zb,zc',zd⟩

theorem twoGate {p q : Probe} {k ε : ℝ} (kp : 0<k) (ku : k<H-L)
    (aA : 0≤p.A) (aB : 3*p.A/2<p.B) (bA : 0≤q.A) (bB : 3*q.A/2<q.B)
    (lp : 2*ε<obsGap Z p.B p.A k L) (mp : 2*ε<obsGap Z p.B p.A k (mid k))
    (mq : 2*ε<obsGap Z q.B q.A k (mid k)) (rq : 2*ε<obsGap Z q.B q.A k (H-k)) :
    feasibleFor (two p q) ε (k/32) := by
  have midl : L<mid k := by unfold mid; linarith
  have midr : mid k<H-k := by unfold mid; linarith
  have lpos : 0<L := by norm_num [L]
  have midpos := lpos.trans midl
  have directed (u v : ℝ) (iu : I u) (iv : I v) (far : 2*(k/32)<rfun v-rfun u) :
      ¬closeFor (two p q) ε u v := by
    obtain ⟨ul,_,tu,fu⟩ := params u iu
    obtain ⟨_,vu,tv,fv⟩ := params v iv
    have large : G u+k<G v := by linarith only [fu,fv,far]
    have upper : G u≤H-k := by linarith
    have start : L≤G u+k := by linarith
    have lift (w : Probe) (wa : 0≤w.A) (wm : 3*w.A/2<w.B)
        (out : 2*ε<obsGap Z w.B w.A k (G u)) : 2*ε<readCurve w v-readCurve w u := by
      obtain dd := obsStrict w.B w.A _ _ wa wm start large
      change 2*ε < obs w.B w.A (tau Z (G u+k))-obs w.B w.A (tau Z (G u)) at out
      rw [tv] at dd; rw [tu] at out
      have d : readCurve w v-readCurve w u=obs w.B w.A v-obs w.B w.A u := by
        unfold readCurve g obs; ring
      rw [d]; linarith only [out,dd]
    intro close
    rcases le_total (G u) (mid k) with left|right
    · have ep := actualEndpoint Z p.B p.A k L (G u) (mid k) aA kp lpos ul left
      have h := lift p aA aB ((lt_min lp mp).trans_le ep)
      exact not_lt_of_ge ((le_abs_self _).trans (close false)) h
    · have ep := actualEndpoint Z q.B q.A k (mid k) (G u) (H-k) bA kp midpos right upper
      have h := lift q bA bB ((lt_min mq rq).trans_le ep)
      exact not_lt_of_ge ((le_abs_self _).trans (close true)) h
  rw [menuPairs]
  intro a b ia ib cl
  apply abs_le.mpr; constructor
  · by_contra! f
    exact directed b a ib ia (by linarith only [f]) (fun i => by rw [abs_sub_comm]; exact cl i)
  · by_contra! f
    exact directed a b ia ib f cl

theorem physicalStrict {t ε : ℝ} (ht : 0<t) (tu : t<1) (hp : 0<P t) (he : 0≤ε) (cal : M t=2*ε) :
    ∃ a b k : ℝ, ∃ al : 0≤a, ∃ au : a≤1/3, ∃ bl : 0≤b, ∃ bu : b≤1/3,
      a<b ∧ 0<k ∧ k/32<t/63 ∧
      feasibleFor (two (Switch.trueZ a al au) (Switch.trueZ b bl bu)) ε (k/32) ∧
      minimax (two (Switch.trueZ a al au) (Switch.trueZ b bl bu)) ε<t/63 := by
  obtain ⟨k,a,b,kp,kk,al,au,bl,bu,ab,ma,mb,lp,mp,mq,rq⟩ := slightlyShorter ht tu hp
  rw [cal] at lp mp mq rq
  have ku : k<H-L := by unfold k0 at kk; unfold H L; linarith
  have frac : k/32<t/63 := by unfold k0 at kk; linarith
  let p := Switch.trueZ a al.le au.le; let q := Switch.trueZ b bl.le bu.le
  have f : feasibleFor (two p q) ε (k/32) := twoGate kp ku (zvalid al.le au.le).2.2 ma
    (zvalid bl.le bu.le).2.2 mb lp mp mq rq
  exact ⟨a,b,k,al.le,au.le,bl.le,bu.le,ab,kp,frac,f,((minimax_iff _ he).mp f).trans_lt frac⟩

#print axioms widthAt
#print axioms slightlyShorter
#print axioms twoGate
#print axioms physicalStrict
end SACQTwoRead.FiniteNoise.Lower
