import NearSaturation
import Full
noncomputable section
open SACQ SACQHardware SACQClosed SACQBranch SACQOuter Set
namespace SACQTwoRead.FiniteNoise.Switch

theorem rightContrast {t : ℝ} (ht : t<1) :
    (rfun (3/4) - rfun (3/4-rho t))/2 = t/63 := by
  have h : 7-4*t≠0 := by linarith
  have k : (30-16*(3/4-rho t))*(7-4*t)=126 := by
    unfold rho
    field_simp [h]; ring
  have non : 30-16*(3/4-rho t)≠0 := by intro hh; rw [hh,zero_mul] at k; norm_num at k
  have inv : 1/(30-16*(3/4-rho t)) = (7-4*t)/126 := by
    apply (div_eq_div_iff non (by norm_num)).mpr
    linarith only [k]
  unfold rfun; rw [inv]; ring

theorem supportScale {v : ℝ} (hv : 0≤v) (vh : v≤1/3) :
    ZLocal.D v = (zB v + W v*zA v)/4 := by
  calc
    _ = (ZLocal.U v+4*v*(ZLocal.T v))/ZLocal.K v :=
      (ZLocal.extremalAt v hv (by linarith)).symm.trans
        (ZLocal.tangentAt v _ hv (by linarith))
    _ = _ := by unfold ZLocal.U ZLocal.K ZLocal.T zB z3 zA z4 zc W; ring

theorem branchOptimizer {t : ℝ} (ht : 0<t) (tu : t<1) (hp : P t≤0) :
    ∃ v : ℝ, 0≤v ∧ v≤1/3 ∧ W v=3/2-rho t ∧ M t=Cr t (zB v) (zA v) ∧
    M t=margin (zB v) (zA v) t ∧ 3*zA v/2 < zB v := by
  obtain ⟨x,v,ix,eq,v0,vx,br,major,_gate⟩ := optimalDesign ht tu
  have vu := vx.trans ix.2
  have upper (w : V) : margin (zB w) (zA w) t≤margin (zB v) (zA v) t :=
    major _ _ _ _ _ (zContinuousHardware w w.2.1 (zvalid w.2.1 w.2.2).1)
  have max' : IsGreatest (S t) (margin (zB v) (zA v) t) :=
    ⟨⟨(⟨v,v0,vu⟩ : V),rfl⟩, by rintro y ⟨w,rfl⟩; exact upper w⟩
  have exactM : M t=margin (zB v) (zA v) t := max'.csSup_eq
  obtain ⟨_,_,_,_,dp,sp,su,eqw⟩ := widths ht tu
  obtain ⟨_,slo,strict⟩ := SACQOuter.slope ix.1 ix.2 eq v0 vx sp su
  have dif := objectiveDifference t (zB v) (zA v)
  rw [eqw] at dif
  have right : Cr t (zB v) (zA v) ≤ Cl t (zB v) (zA v) := by
    nlinarith only [dif,mul_le_mul_of_nonneg_left slo dp.le]
  have bd : Bₙ t/Bₑ t=3/2-rho t := by
    unfold Bₙ Bₑ rho
    have h : 7-4*t≠0 := by linarith
    field_simp [h]; ring_nf; field_simp [show 7-t*4≠0 by linarith]; ring
  obtain ⟨pos,_,_⟩ := trueBranch t x ht.le tu.le ix.1 ix.2 eq
  rw [bd] at pos
  have wx : W v=3/2-rho t := by
    rcases br with ⟨le,rfl⟩|⟨_,ev⟩
    · apply le_antisymm le
      exact le_of_not_gt (fun h => (not_lt_of_ge hp) (pos.mpr h))
    · exact ev
  exact ⟨v,v0,vu,wx,by rw [exactM,repr,min_eq_right right],exactM,strict⟩

/-- Even observing the continuum of all genuine probes admits the right
endpoint chord with a single record; this is not a one-probe optimality claim. -/
theorem edgeInvisible {t v ε : ℝ} (ht : 0<t) (tu : t<1)
    (hv : 0≤v) (vu : v≤1/3) (w : W v=3/2-rho t)
    (scale : 2*ε=Cr t (zB v) (zA v)) :
    closeFor (id : Probe → Probe) ε (3/4-rho t) (3/4) := by
  have rp := (widths ht tu).2.2.1
  let m := ZLocal.T v; let h := rho t/2
  have h0 : 0≤h := by dsimp [h]; linarith
  have wm : 2*m=3/2-rho t := by dsimp [m,ZLocal.T]; unfold W at w; linarith
  have hl : m-h=3/4-rho t := by dsimp [h]; linarith
  have hr : m+h=3/4 := by dsimp [h]; linarith
  have budget : 2*h*ZLocal.D v=2*ε := by
    rw [scale,supportScale hv vu,w]; unfold Cr h; ring
  rw [←hl,←hr]
  intro p
  rw [exactSecant,abs_mul,abs_of_nonneg (show 0≤2*h by positivity),←budget]
  apply mul_le_mul_of_nonneg_left (ZLocal.abs_slope_le hv (by linarith : v≤2/5) p) (by positivity)

def fixed (p : Probe) : Unit → Probe := fun _ => p
def trueZ (v : ℝ) (hv : 0≤v) (vu : v≤1/3) : Probe :=
  ⟨z0 v/zc v,z1 v/zc v,z2 v/zc v,zB v,zA v,
    zContinuousHardware v hv (zvalid hv vu).1⟩

theorem upperBranch {t ε : ℝ} (ht : 0<t) (tu : t<1) (hp : P t≤0)
    (he : 0≤ε) (cal : M t=2*ε) :
    ∃ v : ℝ, ∃ hv : 0≤v, ∃ vu : v≤1/3,
      W v=3/2-rho t ∧
      feasibleFor (fixed (trueZ v hv vu)) ε (t/63) ∧
      (∀ {ι : Type} (P' : ι→Probe) (r : ℝ), feasibleFor P' ε r → t/63≤r) ∧
      minimax (fixed (trueZ v hv vu)) ε=t/63 ∧ minimax (id : Probe → Probe) ε=t/63 := by
  obtain ⟨v,hv,vu,w,cr,marg,strict⟩ := branchOptimizer ht tu hp
  let p := trueZ v hv vu
  obtain ⟨f,hf⟩ := (exactFixed (z0 v/zc v) (z1 v/zc v) (z2 v/zc v) (zB v) (zA v)
    ε t he ht tu (zvalid hv vu).2.2 strict).mpr (le_of_eq (cal.symm.trans marg))
  have single : feasibleFor (fixed p) ε (t/63) := by
    refine ⟨fun y => f (y ()),?_⟩
    intro a ha y hy
    exact hf a ha (y ()) (hy ())
  have cl := edgeInvisible ht tu hv vu w (cal.symm.trans cr)
  obtain ⟨_,_,rp,ru,_,_,_,_⟩ := widths ht tu
  have il : I (3/4-rho t) := ⟨by linarith,by linarith⟩
  have ir : I (3/4) := by constructor <;> norm_num
  have low {ι : Type} (P' : ι→Probe) (r : ℝ) (fe : feasibleFor P' ε r) : t/63≤r := by
    have z := (menuPairs P' ε r).mp fe _ _ il ir (fun i => cl (P' i))
    linarith only [(abs_le.mp z).2,rightContrast tu]
  exact ⟨v,hv,vu,w,single,fun P' r h => low P' r h,Near.certEq (fixed p) he single (low (fixed p)),
    Near.certEq (id : Probe → Probe) he (Near.toAll _ single) (low (id : Probe → Probe))⟩

#print axioms rightContrast
#print axioms supportScale
#print axioms branchOptimizer
#print axioms edgeInvisible
#print axioms trueZ
#print axioms upperBranch
end SACQTwoRead.FiniteNoise.Switch
