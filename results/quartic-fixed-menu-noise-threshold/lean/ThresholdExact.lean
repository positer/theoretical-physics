import PhysicalPair
noncomputable section
open Filter Set SACQ SACQHardware SACQClosed SACQBranch SACQOuter SACQChord SACQActual
namespace SACQTwoRead.FiniteNoise.Lower
open Switch

theorem toRaw {ε r : ℝ} (p : Probe) (fe : feasibleFor (fixed p) ε r) : achievable ε r := by
  obtain ⟨f,hf⟩ := fe
  exact ⟨p.c,p.d,p.e,p.B,p.A,p.legal,fun y => f (fun _ => y),
    fun a ha y hy => hf a ha (fun _ => y) (fun _ => hy)⟩

theorem fromRaw {ε r : ℝ} (fe : achievable ε r) : ∃ p : Probe, feasibleFor (fixed p) ε r := by
  obtain ⟨c,d,e,B,A,hw,f,hf⟩ := fe
  let p : Probe := ⟨c,d,e,B,A,hw⟩
  exact ⟨p,fun y => f (y ()),fun a ha y hy => hf a ha (y ()) (hy ())⟩

theorem belowRootPositive {t tc : ℝ} (tl : 0<t) (tc1 : tc≤1) (ltc : t<tc) (cz : P tc=0) : 0<P t := by
  have cp := tl.trans ltc
  have ya : 0≤(1-tc)/tc := div_nonneg (sub_nonneg.mpr tc1) cp.le
  have ylt : (1-tc)/tc < (1-t)/t := by
    apply (div_lt_div_iff₀ cp tl).mpr; nlinarith only [ltc]
  have my := monotoneY _ _ ya ylt
  have zm : tc^7*Y ((1-tc)/tc)=0 := (seventhTransform tc cp.ne').symm.trans cz
  have z := (mul_eq_zero.mp zm).resolve_left (pow_ne_zero 7 cp.ne')
  rw [z] at my
  rw [seventhTransform t tl.ne']; exact mul_pos (pow_pos tl 7) my

theorem belowCut {tc ε : ℝ} (cp : 0<tc) (cu : tc<1) (cz : P tc=0)
    (ep : 0<ε) (cut : ε<M tc/2) :
    ∃ p q : Probe, ∃ r w : ℝ, feasibleFor (two p q) ε r ∧ r<w ∧
      IsLeast {s : ℝ | achievable ε s} w ∧ ∀ f : Probe, r<minimax (fixed f) ε := by
  obtain ⟨_,_,_,_,gate⟩ := maximumGate cp cu
  have bound : M tc<3/2 := by
    by_contra! bad
    have F := (gate (3/4) (by norm_num)).mpr (show 2*(3/4:ℝ)≤M tc by linarith)
    linarith only [(sharpSaturated (3/4) (tc/63) le_rfl).mp F,cu]
  have eu : ε<3/4 := by linarith
  obtain ⟨t,it,cal,least⟩ := minimaxInterior ep eu
  have before : t<tc := by
    by_contra! h
    rcases eq_or_lt_of_le h with eq | strict
    · subst t; linarith
    · have b := strictInterior cp it.2 strict
      linarith
  have hp := belowRootPositive it.1 cu.le before cz
  obtain ⟨a,b,k,al,au,bl,bu,_,_,kr,fe,_⟩ := physicalStrict it.1 it.2 hp ep.le cal
  refine ⟨trueZ a al au,trueZ b bl bu,k/32,t/63,fe,kr,least,?_⟩
  intro f
  have ff := (minimax_iff (fixed f) ep.le).mpr (le_refl (minimax (fixed f) ε))
  exact kr.trans_le (least.2 (toRaw f ff))

def bestOne (ε : ℝ) := sInf (Set.range fun p : Probe => minimax (fixed p) ε)
def bestTwo (ε : ℝ) := sInf (Set.range fun u : Probe × Probe => minimax (two u.1 u.2) ε)

theorem minimaxNonneg {ι : Type*} (P' : ι→Probe) {ε : ℝ} (he : 0≤ε) : 0≤minimax P' ε := by
  have s := (minimax_iff P' he).mpr (le_refl (minimax P' ε))
  have i : I 0 := by constructor <;> norm_num
  have z : closeFor P' ε 0 0 := fun _ => by simp; linarith
  have h := (menuPairs P' _ _).mp s 0 0 i i z
  rw [sub_self,abs_zero] at h; linarith

theorem sharpLow {tc ε : ℝ} (cp : 0<tc) (cu : tc<1) (cz : P tc=0)
    (ep : 0<ε) (cut : ε<M tc/2) : bestTwo ε<bestOne ε := by
  obtain ⟨p,q,r,w,fp,less,least,_⟩ := belowCut cp cu cz ep cut
  have ub : bestTwo ε≤minimax (two p q) ε := by
    apply csInf_le (s:=Set.range fun u : Probe×Probe => minimax (two u.1 u.2) ε)
    · exact ⟨0,by rintro a ⟨v,rfl⟩; exact minimaxNonneg _ ep.le⟩
    · exact ⟨(p,q),rfl⟩
  have ne : (Set.range fun p : Probe => minimax (fixed p) ε).Nonempty := ⟨_,p,rfl⟩
  have lw : w≤bestOne ε := by
    apply le_csInf ne
    rintro _ ⟨f,rfl⟩
    exact least.2 (toRaw f ((minimax_iff _ ep.le).mpr (le_refl (minimax (fixed f) ε))))
  exact ((ub.trans ((minimax_iff _ ep.le).mp fp)).trans_lt less).trans_le lw

theorem whenAttained {ε : ℝ} (ep : 0≤ε) (p : Probe) (fe : feasibleFor (fixed p) ε (minimax id ε)) :
    bestOne ε=minimax (id : Probe → Probe) ε ∧ bestTwo ε=minimax (id : Probe → Probe) ε := by
  have allLower {ι : Type} (P' : ι→Probe) : minimax (id : Probe → Probe) ε≤minimax P' ε :=
    (minimax_iff id ep).mp (Near.toAll P' ((minimax_iff P' ep).mpr (le_refl (minimax P' ε))))
  have lbO : ∀ u∈Set.range (fun f : Probe => minimax (fixed f) ε), minimax (id : Probe → Probe) ε ≤ u := by
    rintro u ⟨f,rfl⟩; exact allLower _
  have lbT : ∀ u∈Set.range (fun f : Probe×Probe => minimax (two f.1 f.2) ε), minimax (id : Probe → Probe) ε ≤ u := by
    rintro u ⟨f,rfl⟩; exact allLower _
  have doubleFe : feasibleFor (two p p) ε (minimax id ε) := by
    obtain ⟨f,h⟩ := fe
    exact ⟨fun y => f (fun _ => y false),fun a ha y hy => h a ha (fun _ => y false) (fun _ => hy false)⟩
  let O : Set ℝ := Set.range (fun f : Probe => minimax (fixed f) ε)
  let Q : Set ℝ := Set.range (fun f : Probe×Probe => minimax (two f.1 f.2) ε)
  have pO : minimax (fixed p) ε∈O := ⟨p,rfl⟩
  have pQ : minimax (two p p) ε∈Q := ⟨(p,p),rfl⟩
  have lo : minimax (id : Probe→Probe) ε≤sInf O := le_csInf ⟨_,pO⟩ lbO
  have lt : minimax (id : Probe→Probe) ε≤sInf Q := le_csInf ⟨_,pQ⟩ lbT
  have uo := (csInf_le (s:=O) ⟨_,lbO⟩ pO).trans ((minimax_iff (fixed p) ep).mp fe)
  have ut := (csInf_le (s:=Q) ⟨_,lbT⟩ pQ).trans ((minimax_iff (two p p) ep).mp doubleFe)
  exact ⟨le_antisymm uo lo,le_antisymm ut lt⟩

theorem exactPhaseDiagram :
    ∃ tc : ℝ, lroot<tc ∧ tc<uroot ∧ P tc=0 ∧ ∀ ε : ℝ, 0≤ε →
      ((bestTwo ε<bestOne ε) ↔ (0<ε ∧ ε<M tc/2)) ∧
      ((ε=0 ∨ M tc/2≤ε) →
          bestOne ε=minimax (id : Probe → Probe) ε ∧ bestTwo ε=minimax (id : Probe → Probe) ε) := by
  obtain ⟨tc,tl,tu,cz,above⟩ := thresholdToInfinity
  have cp : 0<tc := lt_trans (by norm_num [lroot]) tl
  have cu : tc<1 := lt_trans tu (by norm_num [uroot])
  refine ⟨tc,tl,tu,cz,?_⟩
  intro ε ep
  have same (h : ε=0 ∨ M tc/2≤ε) :
      bestOne ε=minimax (id : Probe → Probe) ε ∧ bestTwo ε=minimax (id : Probe → Probe) ε := by
    rcases h with e|cut
    · subst ε
      obtain ⟨p,fe⟩ := fromRaw ((zeroNoise 0).mpr le_rfl)
      have eq : minimax (id : Probe → Probe) 0=0 :=
        le_antisymm ((minimax_iff _ le_rfl).mp (Near.toAll _ fe)) (minimaxNonneg _ le_rfl)
      have f0 : feasibleFor (fixed p) 0 (minimax (id : Probe→Probe) 0) := by rw [eq]; exact fe
      exact whenAttained le_rfl _ f0
    · obtain ⟨p,fe,_⟩ := above ε cut
      exact whenAttained ep p fe
  refine ⟨⟨?_,fun h => sharpLow cp cu cz h.1 h.2⟩,same⟩
  intro strict
  by_contra! no
  have z : ε=0 ∨ M tc/2≤ε := by
    rcases eq_or_lt_of_le ep with e|p
    · exact Or.inl e.symm
    · exact Or.inr (no p)
  obtain ⟨o,w⟩ := same z
  linarith only [strict,o,w]

#print axioms belowCut
#print axioms sharpLow
#print axioms exactPhaseDiagram
end SACQTwoRead.FiniteNoise.Lower
