import FiniteCertificate

namespace QStrip.Cert
open QStrip.GateGeometry QStrip.RealSupport
noncomputable section
/-- Published claims are parameterized by the exact shape parameter v, not by
rounding its noise, and concern the original arbitrary decoder. -/
def noiseAt (v : ℝ) := (a-T v)*D v
def riskAt (v : ℝ) := (a-T v)/(16*((b-T v)^2-(a-T v)^2))

def Exact (v : ℝ) (n : ℕ) : Prop :=
  (∃ P : Fin n→QStrip.Probe, (∀i,(P i).Admissible) ∧ QStrip.feasible P (noiseAt v) (riskAt v)) ∧
  (∀ m (P : Fin m→QStrip.Probe), (∀j,(P j).Admissible) → QStrip.feasible P (noiseAt v) (riskAt v) → n≤m) ∧
  (∀ m (P : Fin m→QStrip.Probe) r, (∀j,(P j).Admissible) → QStrip.feasible P (noiseAt v) r → riskAt v ≤ r)

end
end QStrip.Cert

namespace QStrip.RationalCert
open QStrip.Cert QStrip.RealSupport QStrip.GateGeometry
def A : ℚ := 3/4
def B : ℚ := 15/8
def t (u : ℚ) := (u+u^3)/2
def d (u : ℚ) := 1/((1-u^2)*(1-u^4))
def l (u : ℚ) := 4*u/((1-u^2)*(1-u^4)^2)
def tanq (u y : ℚ) := d u + l u*(y-t u)
def val (e k y h : ℚ) := k*y^2*h^2-2*e*h-k*e^2
def res (k y h : ℚ) := k*((B-y)^2-h^2)-2*h
def eps (v : ℚ) := (A-t v)*d v
def risk (v : ℚ) := (A-t v)/(16*((B-t v)^2-(A-t v)^2))

@[simp, norm_cast] theorem cast_A : (A : ℝ)=a := by norm_num [A,a]
@[simp, norm_cast] theorem cast_B : (B : ℝ)=b := by norm_num [B,b]
@[simp, norm_cast] theorem cast_t (u : ℚ) : (t u : ℝ)=T u := by norm_num [t,T]
@[simp, norm_cast] theorem cast_d (u : ℚ) : (d u : ℝ)=D u := by norm_num [d,D]
@[simp, norm_cast] theorem cast_l (u : ℚ) : (l u : ℝ)=L u := by norm_num [l,L,J]
@[simp, norm_cast] theorem cast_tanq (u y : ℚ) : (tanq u y : ℝ)=tan u y := by simp [tanq,tan]
@[simp, norm_cast] theorem cast_val (e k y h : ℚ) : (val e k y h : ℝ)=test e k y h := by simp [val,test]
@[simp, norm_cast] theorem cast_res (k y h : ℚ) : (res k y h : ℝ)=residual k y h := by simp [res,Cert.residual]
@[simp, norm_cast] theorem cast_eps (v : ℚ) : (eps v : ℝ)=noiseAt v := by simp [eps,noiseAt]
@[simp, norm_cast] theorem cast_risk (v : ℚ) : (risk v : ℝ)=riskAt v := by simp [risk,riskAt]

structure Dataset (n : ℕ) where
  v : ℚ
  k : ℚ
  e : ℚ
  left : ℚ
  nodes : ℕ→ℚ
  u : Fin n→ℚ
  x : Fin n→ℚ
  h : Fin n→ℚ
  wit : Fin n→Fin n→ℚ

def Head {n} (s : Dataset n) : Prop :=
  0<s.k ∧ 0<s.e ∧ -A<s.left ∧ s.left<t s.v ∧ t s.v<A ∧ s.k*(B-A)<1 ∧
  res s.k s.left (s.left+A)=0 ∧ res s.k (t s.v) (A-t s.v)=0 ∧
  s.e=eps s.v ∧ s.k/32 = risk s.v ∧ |s.v|≤2/5 ∧ 0≤t s.v ∧
  (16/3)*(t s.v-s.left)<2*(3/5) ∧ s.nodes 0=0 ∧ s.nodes n=t s.v-s.left

def GE (e k y h : ℚ) : Prop := 0≤h ∧ 0≤val e k y h
def Seg {n} (s : Dataset n) (i : Fin n) : Prop :=
  let m := t s.v; let u := s.u i; let x := s.nodes i; let y := s.nodes (i+1)
  |u|≤2/5 ∧ 0≤x ∧ x<y ∧ GE s.e s.k (B-m+x) (tanq u (m-x)) ∧ GE s.e s.k (B-m+y) (tanq u (m-y))
def Pt {n} (s : Dataset n) (i : Fin n) : Prop :=
  let x := s.x i; let h := s.h i; 0<x ∧ x<t s.v-s.left ∧ 3/5≤h ∧ val s.e s.k (B-t s.v+x) h≤0
def Pair {n} (s : Dataset n) (i j : Fin n) : Prop :=
  let x := s.x i; let y := s.x j; let u := s.wit i j; let z := t s.v-t u
  |u|≤2/5 ∧ x<z ∧ z<y ∧ (y-x)*d u < (y-z)*s.h i+(z-x)*s.h j

instance {n} (s : Dataset n) : Decidable (Head s) := by unfold Head;infer_instance
instance (e k y h : ℚ) : Decidable (GE e k y h) := by unfold GE;infer_instance
instance {n} (s : Dataset n) (i : Fin n) : Decidable (Seg s i) := by unfold Seg;infer_instance
instance {n} (s : Dataset n) (i : Fin n) : Decidable (Pt s i) := by unfold Pt;infer_instance
instance {n} (s : Dataset n) (i j : Fin n) : Decidable (Pair s i j) := by unfold Pair;infer_instance

macro "liftq " h:term : tactic => `(tactic| first
  | simpa using (Rat.cast_lt (K:=ℝ)).2 $h
  | simpa using (Rat.cast_le (K:=ℝ)).2 $h
  | simpa using congrArg (fun w : ℚ => (w:ℝ)) $h)
private theorem ge_sound {e k y h : ℚ} (he : 0<(e:ℝ)) (hk : 0<(k:ℝ)) (hy : 0<(y:ℝ))
    (p : GE e k y h) : F e k y ≤ (h:ℝ) := by
  have h0 : (0:ℝ)≤h := by liftq p.1
  apply (sign_test he hk hy h0).1.mpr
  liftq p.2

theorem exact_of_checks {n : ℕ} (hn : 0<n) (s : Dataset n) (H : Head s)
    (Cs : ∀ i, Seg s i) (Cp : ∀ i, Pt s i) (Cj : ∀ i j, i<j → Pair s i j) :
    Exact s.v n := by
  obtain ⟨kp,ep,left,ordered,right,small,eqL,eqR,eqe,eqr,hv,mp,width,d0,dn⟩ := H
  let M : ℝ := T s.v
  let S : Domain :=
    { M:=M, l:=s.left, k:=s.k, e:=s.e, kp:=by liftq kp, ep:=by liftq ep
      left:=by liftq left, ordered:=by dsimp [M];liftq ordered
      right:=by dsimp [M];liftq right, small:=by liftq small
      eqL:=by liftq eqL, eqR:=by dsimp [M];liftq eqR }
  have se : S.e = noiseAt s.v := by dsimp only [S];liftq eqe
  have sr : S.k/32 = riskAt s.v := by dsimp only [S];liftq eqr
  have hWidth : (16/3)*(S.M-S.l)<2*(3/5) := by dsimp [S,M];liftq width
  let nodes := fun (j:ℕ) => (s.nodes j:ℝ)
  let u := fun (i:Fin n) => (s.u i:ℝ)
  let px := fun (i:Fin n) => (s.x i:ℝ)
  let ph := fun (i:Fin n) => (s.h i:ℝ)
  have Head0 : nodes 0=0 := by dsimp [nodes];liftq d0
  have HeadN : nodes n=S.M-S.l := by dsimp [nodes,S,M];liftq dn
  have cover := cover_real S n hn nodes u Head0 HeadN (fun i => by
    obtain ⟨hu,px0,xy,g1,g2⟩ := Cs i
    refine ⟨by dsimp [u];liftq hu,by dsimp [nodes];liftq px0,by dsimp [nodes];liftq xy,?_,?_⟩
    · have pos : 0<(↑(B-t s.v+s.nodes i):ℝ) := by
        liftq (show 0<B-t s.v+s.nodes i from by linarith only [right,px0,show A<B by norm_num [A,B]])
      simpa only [Rat.cast_add,Rat.cast_sub,cast_tanq,cast_t,cast_B,nodes,u,S,M] using
        ge_sound S.ep S.kp pos g1
    · have pos : 0<(↑(B-t s.v+s.nodes (i+1)):ℝ) := by
        liftq (show 0<B-t s.v+s.nodes (i+1) from by linarith only [right,px0,xy,show A<B by norm_num [A,B]])
      simpa only [Rat.cast_add,Rat.cast_sub,cast_tanq,cast_t,cast_B,nodes,u,S,M] using
        ge_sound S.ep S.kp pos g2)
  have low := pack_real S n px ph hWidth (fun i => by
    obtain ⟨h0,hX,hp,lo⟩ := Cp i
    refine ⟨by dsimp [px];liftq h0,by dsimp [px,S,M];liftq hX,by dsimp [ph];liftq hp,?_⟩
    have zp : 0<b-S.M+px i := by
      have hh : 0<px i := by dsimp [px];liftq h0
      linarith only [S.right, hh,show a<b by norm_num]
    have hpos : 0≤ph i := by dsimp [ph];liftq (le_trans (by norm_num : (0:ℚ)≤3/5) hp)
    apply (sign_test S.ep S.kp zp hpos).2.mpr
    dsimp only [S,M,px,ph];liftq lo) (fun i j hj => by
      obtain ⟨wu,xl,yr,ob⟩ := Cj i j hj
      refine ⟨s.wit i j,?_,?_,?_,?_⟩
      · liftq wu
      · dsimp only [S,M,px];liftq xl
      · dsimp only [S,M,px];liftq yr
      · dsimp only [S,M,px,ph];liftq ob)
  unfold Exact; rw [←se,←sr]
  refine ⟨cover,low,?_⟩
  intro m P r hp hf
  apply no_smaller_risk S P hp (u:=(s.v:ℝ)) _ rfl _ _ hf
  · liftq hv
  · dsimp [S,M];liftq mp
  · exact se
end QStrip.RationalCert
