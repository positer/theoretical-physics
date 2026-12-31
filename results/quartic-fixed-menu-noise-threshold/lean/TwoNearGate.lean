import ThresholdExact
noncomputable section
open SACQ SACQHardware SACQClosed SACQBranch SACQOuter SACQChord SACQActual SACQGate
open SACQTwoRead.FiniteNoise.Lower
namespace SACQTwoRead.FiniteNoise.TwoNear
theorem twoGateClosed {p q : Probe} {k ε split : ℝ} (kp : 0<k) (hsL : L≤split) (hsR : split≤H-k)
    (aA : 0≤p.A) (aB : 3*p.A/2<p.B) (bA : 0≤q.A) (bB : 3*q.A/2<q.B)
    (lp : 2*ε≤obsGap Z p.B p.A k L) (mp : 2*ε≤obsGap Z p.B p.A k split)
    (mq : 2*ε≤obsGap Z q.B q.A k split) (rq : 2*ε≤obsGap Z q.B q.A k (H-k)) :
    feasibleFor (two p q) ε (k/32) := by
  have lpos : 0<L := by norm_num [L]
  have midpos := lpos.trans_le hsL
  have directed (u v : ℝ) (iu : I u) (iv : I v) (far : 2*(k/32)<rfun v-rfun u) :
      ¬closeFor (two p q) ε u v := by
    obtain ⟨ul,_,tu,fu⟩ := params u iu
    obtain ⟨_,vu,tv,fv⟩ := params v iv
    have large : G u+k<G v := by linarith only [fu,fv,far]
    have upper : G u≤H-k := by linarith
    have start : L≤G u+k := by linarith
    have lift (w : Probe) (wa : 0≤w.A) (wm : 3*w.A/2<w.B)
        (out : 2*ε≤obsGap Z w.B w.A k (G u)) : 2*ε<readCurve w v-readCurve w u := by
      obtain dd := obsStrict w.B w.A _ _ wa wm start large
      change 2*ε ≤ obs w.B w.A (tau Z (G u+k))-obs w.B w.A (tau Z (G u)) at out
      rw [tv] at dd; rw [tu] at out
      have d : readCurve w v-readCurve w u=obs w.B w.A v-obs w.B w.A u := by
        unfold readCurve g obs; ring
      rw [d]; linarith only [out,dd]
    intro close
    rcases le_total (G u) split with left|right
    · have ep := actualEndpoint Z p.B p.A k L (G u) split aA kp lpos ul left
      have h := lift p aA aB ((le_min lp mp).trans ep)
      exact not_lt_of_ge ((le_abs_self _).trans (close false)) h
    · have ep := actualEndpoint Z q.B q.A k split (G u) (H-k) bA kp midpos right upper
      have h := lift q bA bB ((le_min mq rq).trans ep)
      exact not_lt_of_ge ((le_abs_self _).trans (close true)) h
  rw [menuPairs]
  intro a b ia ib cl
  apply abs_le.mpr; constructor
  · by_contra! f
    exact directed b a ib ia (by linarith only [f]) (fun i => by rw [abs_sub_comm]; exact cl i)
  · by_contra! f
    exact directed a b ia ib f cl


#print axioms twoGateClosed
end SACQTwoRead.FiniteNoise.TwoNear
