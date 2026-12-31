import TwoNearInterval
import TwoNearGate
noncomputable section
open SACQ SACQHardware SACQClosed SACQBranch SACQOuter SACQChord SACQActual SACQGate
open SACQTwoRead.FiniteNoise.Lower SACQTwoRead.FiniteNoise.Switch
namespace SACQTwoRead.FiniteNoise.TwoNear

theorem basicBounds {v : ℝ} (lo : 11/50≤v) (hi : v≤6/25) :
    0<width v ∧ width v<3/2 ∧ 0<s v ∧ s v<1 ∧ 0<den v ∧
    0<num v ∧ 0<zc v ∧ 0≤zA v ∧ 3*zA v/2<zB v ∧ 0≤eps v := by
  have va : 0≤v := by linarith
  have vu : v≤1/3 := by linarith
  obtain ⟨_,cp,ap⟩ := zvalid va vu
  have v3 := pow_le_pow_left₀ va hi 3
  have wp : 0<W v := by unfold W; linarith only [lo,pow_nonneg va 3]
  have dl : 0<width v := by unfold width W; norm_num at v3; linarith
  have du : width v<3/2 := by unfold width; linarith
  have d : 0<9+8*width v := by linarith
  have za : 3*zA v/2<zB v := by
    unfold zA zB
    rw [show 3*(z4 v/zc v)/2=(3*z4 v/2)/zc v by ring,div_lt_div_iff_of_pos_right cp]
    linarith only [monoZ lo hi]
  exact ⟨dl,du,div_pos (by linarith) d,(div_lt_one d).mpr (by linarith),
    mul_pos (by norm_num) d,mul_pos (by norm_num) dl,cp,ap,za,
    div_nonneg (mul_nonneg dl.le (by linarith only [za,ap,mul_nonneg wp.le ap])) (by norm_num)⟩

theorem calibration {v : ℝ} (d : 0<width v) :
    k0 (s v)=num v/den v ∧ rho (s v)=width v ∧
    2*eps v=Cr (s v) (zB v) (zA v) := by
  have n : 0<9+8*width v := by linarith
  have r : 7-4*s v=63/(9+8*width v) := by
    unfold s; field_simp [n.ne']; ring
  have r0 : 7-4*s v≠0 := by rw [r]; positivity
  have re : rho (s v)=width v := by
    unfold rho; rw [r]; unfold s; field_simp [n.ne']; ring
  refine ⟨?_,re,?_⟩
  · unfold k0 s num den; field_simp [n.ne']; ring
  · unfold Cr eps; rw [re]; unfold width; ring

theorem gapPidentity {g n x : ℝ} (hp : 0<g) (dn : 0<n) (xp : 0<x) :
    SACQChord.gap Z 4 0 (x/n) g=x/(g*(g*n+x)) := by
  have y : 0<g*n+x := by positivity
  have r : g+x/n=(g*n+x)/n := by field_simp [dn.ne']
  unfold SACQChord.gap obs tau
  rw [r]
  field_simp [dn.ne', hp.ne',y.ne']
  <;> ring

theorem gapQidentity {g n x c a b : ℝ} (hp : 0<g) (dn : 0<n) (xp : 0<x) (cp : 0<c) :
    SACQChord.gap Z (b/c) (a/c) (x/n) g=
    x*((b+15/4*a)*g*(g*n+x)-a*((g*n+x)+g*n))/(4*c*(g*(g*n+x))^2) := by
  have y : 0<g*n+x := by positivity
  have r : g+x/n=(g*n+x)/n := by field_simp [dn.ne']
  unfold SACQChord.gap obs tau Z
  rw [r]
  field_simp [dn.ne', hp.ne',cp.ne',y.ne']
  <;> ring

theorem budget {v : ℝ} (cp : 0<zc v) : 2*eps v=width v*amp v/(4*zc v) := by
  unfold eps amp zA zB; field_simp [cp.ne']; ring

theorem leftMiddle {v g : ℝ} (lo : 11/50≤v) (hi : v≤6/25) (gp : 0<g)
    (p : 0<polynomialP v g) : 2*eps v≤SACQChord.gap Z 4 0 (k0 (s v)) g := by
  obtain ⟨dp,_,_,_,dn,np,cp,_,_,_⟩ := basicBounds lo hi
  have yp : 0<g*den v+num v := by positivity
  rw [budget cp,(calibration dp).1,gapPidentity gp dn np]
  apply (div_le_div_iff₀ (by positivity) (mul_pos gp yp)).mpr
  unfold polynomialP yN at p; linarith only [p]

theorem middleQuartic {v g : ℝ} (lo : 11/50≤v) (hi : v≤6/25) (gp : 0<g)
    (p : 0<polynomialQ v g) : 2*eps v≤gplot v (k0 (s v)) g := by
  obtain ⟨dp,_,_,_,dn,np,cp,_,_,_⟩ := basicBounds lo hi
  have yp : 0<g*den v+num v := by positivity
  unfold gplot obsGap zB zA
  rw [budget cp,(calibration dp).1,gapQidentity gp dn np cp]
  rw [show 4*zc v*(g*(g*den v+num v))^2 = ((g*(g*den v+num v))^2)*(4*zc v) by ring,
        ←div_div _ ((g*(g*den v+num v))^2) (4*zc v)]
  apply (div_le_div_iff_of_pos_right (by positivity)).mpr
  apply (le_div_iff₀ (sq_pos_of_pos (mul_pos gp yp))).mpr
  unfold polynomialQ yN at p; linarith only [p]

theorem actuallyFeasible {v : ℝ} (lo : 11/50≤v) (hi : v≤6/25) :
    feasibleFor (two (trueZ 0 (by norm_num) (by norm_num)) (trueZ v (by linarith) (by linarith)))
       (eps v) (s v/63) := by
  obtain ⟨dp,_,sp,su,dn,np,_,ap,za,_⟩ := basicBounds lo hi
  let k := k0 (s v)
  have kp : 0<k := by dsimp [k,k0]; positivity
  have ls : L≤splitAt v := by unfold L splitAt; linarith
  have gs : 0<splitAt v := lt_of_lt_of_le (by norm_num [L]) ls
  have sr : splitAt v≤H-k := by
    have h : num v/den v≤H-splitAt v := (div_le_iff₀ dn).mpr (by linarith only [splitRoom lo hi])
    dsimp [k]; rw [(calibration dp).1]; linarith
  have lhs := leftMiddle lo hi (show 0<L by norm_num [L]) (leftSlope lo hi)
  have mp := leftMiddle lo hi gs (middleP lo hi)
  have mq := middleQuartic lo hi gs (middleQ lo hi)
  have endQ : 2*eps v ≤ gplot v k (H-k) := by
    rw [(edgeEval sp su v).2, (calibration dp).2.2]
    unfold Cr ev; linarith
  have res := twoGateClosed (p:=trueZ 0 (by norm_num) (by norm_num))
    (q:=trueZ v (by linarith) (by linarith)) (ε:=eps v) kp ls sr
    (by norm_num [trueZ,zA,z4,zc]) (by norm_num [trueZ,zA,z4,zB,z3,zc]) ap za
    (by simpa [trueZ,zB,z3,zA,z4,zc] using lhs)
    (by simpa [trueZ,zB,z3,zA,z4,zc] using mp) mq endQ
  convert res using 1 <;> dsimp [k,k0] <;> ring

#print axioms actuallyFeasible
end SACQTwoRead.FiniteNoise.TwoNear
