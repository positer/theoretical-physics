import Design
import Mathlib.Topology.Order.Compact
open SACQ SACQHardware SACQClosed SACQBranch SACQActual SACQGate SACQDecoder
noncomputable section
namespace SACQOuter
abbrev V := Set.Icc (0:ℝ) (1/3)
abbrev T := Set.Icc (0:ℝ) 1
def S (t : ℝ) : Set ℝ := Set.range (fun v : V => margin (zB v) (zA v) t)
def M (t : ℝ) := sSup (S t)

theorem maximumGate {t : ℝ} (tp : 0<t) (tu : t<1) :
    ∃ v : V, M t=margin (zB v) (zA v) t ∧ 3*zA v/2<zB v ∧
      (∀ w:V, margin (zB w) (zA w) t≤M t) ∧
      ∀ ε : ℝ, 0≤ε → (achievable ε (t/63) ↔ 2*ε≤M t) := by
  obtain ⟨x,v,ix,eq,v0,vx,_,major,gate⟩ := optimalDesign tp tu
  have vu:=vx.trans ix.2
  let v' : V := ⟨v,v0,vu⟩
  have upper (w : V) : margin (zB w) (zA w) t≤margin (zB v) (zA v) t :=
    major _ _ _ _ _ (zContinuousHardware w w.2.1 (zvalid w.2.1 w.2.2).1)
  have max' : IsGreatest (S t) (margin (zB v) (zA v) t) :=
    ⟨⟨v',rfl⟩, by rintro y ⟨w,rfl⟩; exact upper w⟩
  have exactM : M t=margin (zB v) (zA v) t := max'.csSup_eq
  obtain ⟨_,_,_,_,_,sp,su,_⟩:=widths tp tu
  refine ⟨v',exactM,(slope ix.1 ix.2 eq v0 vx sp su).2.2,?_,?_⟩
  · rw [exactM]; exact upper
  · rw [exactM]; exact gate

theorem strictMargin {a b B A : ℝ} (ia : a∈Set.Icc (0:ℝ) 1) (ib : b∈Set.Icc (0:ℝ) 1)
    (ab : a<b) (hA : 0≤A) (hB : 3*A/2<B) : margin B A a < margin B A b := by
  rw [←twoEndpoints B A a ia.1 ia.2,←twoEndpoints B A b ib.1 ib.2]
  apply edgeStrict B A _ _ hA hB (by linarith [ia.1]) (by linarith)
  unfold H L; linarith [ib.2]

theorem strictInterior {a b : ℝ} (ap : 0<a) (bu : b<1) (ab : a<b) : M a<M b := by
  obtain ⟨v,ev,hs,_,_⟩:=maximumGate ap (ab.trans bu)
  obtain ⟨_,_,_,up,_⟩:=maximumGate (ap.trans ab) bu
  rw [ev]
  exact (strictMargin ⟨ap.le,(ab.trans bu).le⟩ ⟨(ap.trans ab).le,bu.le⟩ ab
    (zvalid v.2.1 v.2.2).2.2 hs).trans_le (up v)

theorem endpoints : M 0=0 ∧ M 1=3/2 := by
  let o : V := ⟨0,by norm_num,by norm_num⟩
  have z0s (w : V) : margin (zB w) (zA w) 0=0 := by norm_num [margin,ell,rho]
  have z1s (w : V) : margin (zB w) (zA w) 1=3*zB w/8 := by
    norm_num [margin,ell,rho]; ring
  constructor
  · have G : IsGreatest (S 0) 0 := ⟨⟨o,z0s o⟩,by rintro y ⟨w,rfl⟩; exact (z0s w).le⟩
    exact G.csSup_eq
  · have G : IsGreatest (S 1) (3/2) := by
      refine ⟨⟨o,?_⟩,?_⟩
      · change margin (zB o) (zA o) 1=3/2
        rw [z1s]; norm_num [o,zB,z3,zc]
      · rintro y ⟨w,rfl⟩
        change margin (zB w) (zA w) 1≤3/2
        rw [z1s]
        have h:=abs_le.mp (sharpCubic _ _ _ _ _ (zContinuousHardware w w.2.1 (zvalid w.2.1 w.2.2).1))
        change _ ∧ zB w≤4 at h
        linarith only [h.2]
    exact G.csSup_eq

theorem continuousCurve : ContinuousOn M (Set.Icc (0:ℝ) 1) := by
  let f : T → V → ℝ := fun t v => margin (zB v) (zA v) t
  have joint : Continuous (fun p : T × V => f p.1 p.2) := by
    have d1 (p:T×V) : 2*(3+4*(p.1:ℝ))≠0 := by have a:=p.1.2.1; linarith
    have d2 (p:T×V) : 2*(7-4*(p.1:ℝ))≠0 := by have b:=p.1.2.2; linarith
    have dz (p:T×V) : zc (p.2:ℝ)≠0 := (zvalid p.2.2.1 p.2.2.2).2.1.ne'
    have cz : Continuous (fun p:T×V => zc (p.2:ℝ)) := by unfold zc; fun_prop
    have cB : Continuous (fun p:T×V => zB (p.2:ℝ)) := by
      unfold zB; apply Continuous.div _ cz dz; unfold z3; fun_prop
    have cA : Continuous (fun p:T×V => zA (p.2:ℝ)) := by
      unfold zA; apply Continuous.div _ cz dz; unfold z4; fun_prop
    have cl : Continuous (fun p:T×V => ell (p.1:ℝ)) := by unfold ell; fun_prop (disch:=exact d1 _)
    have cr : Continuous (fun p:T×V => rho (p.1:ℝ)) := by unfold rho; fun_prop (disch:=exact d2 _)
    unfold f margin; fun_prop
  have allv : IsCompact (Set.univ : Set V) := isCompact_univ
  have c:=allv.continuous_sSup (f:=f) joint
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun x:T => sSup (Set.range (fun a:V => margin (zB a) (zA a) x)))
  simpa [f,Set.image_univ] using c

theorem inverseNoise {ε : ℝ} (ep : 0<ε) (eu : ε<3/4) :
    ∃! t : ℝ, t∈Set.Ioo (0:ℝ) 1 ∧ M t=2*ε := by
  obtain ⟨t,⟨lo,hi⟩,eq⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1) continuousCurve
    (show 2*ε∈Set.Icc (M 0) (M 1) by rw [endpoints.1,endpoints.2]; constructor <;> linarith)
  have eq' : M t=2*ε := eq
  have tp : 0<t := by
    apply lt_of_le_of_ne lo; intro h; rw [←h,endpoints.1] at eq'; linarith
  have tu : t<1 := by
    apply lt_of_le_of_ne hi; intro h; rw [h,endpoints.2] at eq'; linarith
  refine ⟨t,⟨⟨tp,tu⟩,eq'⟩,?_⟩
  rintro y ⟨iy,ey⟩
  rcases lt_trichotomy y t with l|e|r
  · linarith only [strictInterior iy.1 tu l,ey,eq']
  · exact e
  · linarith only [strictInterior tp iy.2 r,ey,eq']

theorem toleranceMono {ε p r : ℝ} (pr : p≤r) (h : achievable ε p) : achievable ε r := by
  obtain ⟨c,d,e,B,A,bounded,f,hf⟩:=h
  exact ⟨c,d,e,B,A,bounded,f,fun m hm y hy => (hf m hm y hy).trans pr⟩

/-- Entire intermediate risk curve with the original (unrestricted) physical
minimax quantifiers and attained minimum over tolerances; this is not only a
decision threshold at a fixed t. -/
theorem minimaxInterior {ε : ℝ} (ep : 0<ε) (eu : ε<3/4) :
    ∃ t : ℝ, t∈Set.Ioo (0:ℝ) 1 ∧ M t=2*ε ∧
      IsLeast {r:ℝ | achievable ε r} (t/63) := by
  obtain ⟨t,⟨it,eq⟩,_⟩:=inverseNoise ep eu
  obtain ⟨_,_,_,_,gate⟩:=maximumGate it.1 it.2
  refine ⟨t,it,eq,(gate ε ep.le).mpr eq.ge,?_⟩
  intro r hr
  by_contra! bad
  let b := (max 0 (63*r)+t)/2
  have b0 : 0<b := by dsimp [b]; linarith only [le_max_left (0:ℝ) (63*r),it.1]
  have low : r≤b/63 := by
    have h:=le_max_right (0:ℝ) (63*r)
    dsimp [b]; linarith only [h,bad]
  have bt : b<t := by have h := max_lt it.1 (by linarith only [bad] : 63*r<t); dsimp [b]; linarith
  obtain ⟨_,_,_,_,gb⟩:=maximumGate b0 (bt.trans it.2)
  have cert := (gb ε ep.le).mp (toleranceMono low hr)
  linarith only [strictInterior b0 it.2 bt,eq,cert]
#print axioms maximumGate
#print axioms strictMargin
#print axioms strictInterior
#print axioms endpoints
#print axioms continuousCurve
#print axioms inverseNoise
#print axioms toleranceMono
#print axioms minimaxInterior
end SACQOuter
