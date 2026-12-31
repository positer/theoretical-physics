import TrueUpperBranch
noncomputable section
open SACQ SACQHardware SACQClosed SACQBranch SACQOuter Set
namespace SACQTwoRead.FiniteNoise.Switch

/-- Noise indexed, not a sufficient-only parametrization truncated near saturation.
The endpoint ε=M(tc)/2 is included. Existence of tc with the rational bracket
uses the exact seventh-degree switch in the original single-read note. -/
theorem wholeUpperInterior {tc ε : ℝ} (cl : 0<tc) (cu : tc<1) (cz : P tc=0)
    (cut : M tc/2≤ε) (eu : ε<3/4) :
    ∃ t v : ℝ, ∃ hv : 0≤v, ∃ vu : v≤1/3,
      t∈Ioo (0:ℝ) 1 ∧ tc≤t ∧ M t=2*ε ∧ W v=3/2-rho t ∧
      feasibleFor (fixed (trueZ v hv vu)) ε (t/63) ∧
      (∀ {ι : Type} (P' : ι→Probe) (r : ℝ), feasibleFor P' ε r → t/63≤r) ∧
      minimax (fixed (trueZ v hv vu)) ε=t/63 ∧ minimax (id : Probe → Probe) ε=t/63 := by
  have gate := maximumGate cl cu
  obtain ⟨z,_,_,upper,_⟩ := gate
  let zeroV : V := ⟨0,by norm_num,by norm_num⟩
  have mp : 0<M tc := by
    have lo := upper zeroV
    obtain ⟨lp,_,rp,_,_,_,_,_⟩ := widths cl cu
    have e : margin (zB zeroV) (zA zeroV) tc=min (ell tc) (rho tc) := by
      norm_num [zeroV,margin,zB,z3,zA,z4,zc]
    rw [e] at lo
    exact (lt_min lp rp).trans_le lo
  have ep : 0<ε := by linarith
  obtain ⟨t,⟨it,me⟩,_⟩ := inverseNoise ep eu
  have ct : tc≤t := by
    apply le_of_not_gt; intro h
    have sm := strictInterior it.1 cu h
    linarith only [sm,cut,me]
  have hp : P t≤0 := by
    rcases eq_or_lt_of_le ct with e | e
    · rw [←e,cz]
    · exact (atMostOneRoot tc t cl it.2.le e cz).le
  obtain ⟨v,hv,vu,w,fe,low,mi,ma⟩ := upperBranch it.1 it.2 hp ep.le me
  exact ⟨t,v,hv,vu,it,ct,me,w,fe,fun p r h => low p r h,mi,ma⟩

theorem existsFixedSaturation {ε : ℝ} (he : 3/4≤ε) :
    ∃ p : Probe, feasibleFor (fixed p) ε (1/63) ∧
      (∀ {ι : Type} (P' : ι→Probe) (r : ℝ), feasibleFor P' ε r → 1/63≤r) ∧
      minimax (fixed p) ε=1/63 ∧ minimax (id : Probe → Probe) ε=1/63 := by
  obtain ⟨c,d,e,B,A,hw,f,hf⟩ := (sharpSaturated ε (1/63) he).mpr le_rfl
  let p : Probe := ⟨c,d,e,B,A,hw⟩
  have single : feasibleFor (fixed p) ε (1/63) :=
    ⟨fun y => f (y ()),fun a ha y hy => hf a ha (y ()) (hy ())⟩
  have ep : 0≤ε := by linarith
  have low {ι : Type} (P' : ι→Probe) (r : ℝ) (h : feasibleFor P' ε r) : 1/63≤r :=
    (allSaturation ε r he).mp (Near.toAll P' h)
  exact ⟨p,single,fun P' r h => low P' r h,Near.certEq _ ep single (low (fixed p)),
      Near.certEq _ ep (Near.toAll _ single) (low (id : Probe → Probe))⟩

theorem thresholdToInfinity :
    ∃ tc : ℝ, lroot<tc ∧ tc<uroot ∧ P tc=0 ∧
      ∀ ε : ℝ, M tc/2≤ε → ∃ p : Probe, feasibleFor (fixed p) ε (minimax id ε) ∧
        minimax (fixed p) ε=minimax (id : Probe → Probe) ε := by
  obtain ⟨tc,ll,uu,eq⟩ := bracketedSwitch
  refine ⟨tc,ll,uu,eq,?_⟩
  intro ε he
  rcases lt_or_ge ε (3/4) with eu|eu
  · have cl : 0<tc := lt_trans (by norm_num [lroot]) ll
    have cu : tc<1 := lt_trans uu (by norm_num [uroot])
    obtain ⟨t,v,hv,vu,_,_,_,_,s,_,f,a⟩ := wholeUpperInterior cl cu eq he eu
    rw [a]; exact ⟨_,s,f⟩
  · obtain ⟨p,s,_,f,a⟩ := existsFixedSaturation eu
    rw [a]; exact ⟨p,s,f⟩

#print axioms wholeUpperInterior
#print axioms existsFixedSaturation
#print axioms thresholdToInfinity
end SACQTwoRead.FiniteNoise.Switch
