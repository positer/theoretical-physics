import GateDecision
open QStrip.RealSupport QStrip.GateGeometry
namespace QStrip.Cert
noncomputable section
def tan (u t : ℝ) := D u + L u*(t-T u)

theorem cover_piece (s : Domain) {u x z y : ℝ} (hx : 0<b-s.M+x)
    (hxy : x<y) (hxz : x≤z) (hzy : z≤y)
    (h1 : F s.e s.k (b-s.M+x) ≤ tan u (s.M-x))
    (h2 : F s.e s.k (b-s.M+y) ≤ tan u (s.M-y)) :
    F s.e s.k (b-s.M+z) ≤ tan u (s.M-z) := by
  have g := secant s.ep s.kp hx
    (add_le_add_right hxz (b-s.M)) (add_le_add_right hzy (b-s.M))
  rw [show b-s.M+y-(b-s.M+x)=y-x by ring, show b-s.M+y-(b-s.M+z)=y-z by ring, show b-s.M+z-(b-s.M+x)=z-x by ring] at g
  have i := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hzy)
  have j := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hxz)
  have ident : (y-z)*tan u (s.M-x)+(z-x)*tan u (s.M-y)=(y-x)*tan u (s.M-z) := by unfold tan; ring
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hxy)).mp
  linarith only [g,i,j,ident]

theorem find_piece (d : ℕ→ℝ) (n : ℕ) (hn : 0<n) {x : ℝ} (hl : d 0≤x) (hr : x≤d n) :
    ∃ i, i<n ∧ d i≤x ∧ x≤d (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : d n≤x
    · exact ⟨n,Nat.lt_succ_self _,h,hr⟩
    · by_cases ee : n=0
      · subst n; linarith
      · obtain ⟨i,hi,g,f⟩ := ih (Nat.pos_of_ne_zero ee) (le_of_not_ge h)
        exact ⟨i,hi.trans (Nat.lt_succ_self _),g,f⟩

theorem cover_real (s : Domain) (n : ℕ) (hn : 0<n) (d : ℕ→ℝ) (u : Fin n→ℝ)
    (d0 : d 0=0) (dn : d n=s.M-s.l)
    (cert : ∀ i : Fin n, |u i|≤2/5 ∧ 0≤d i ∧ d i<d (i+1) ∧
        F s.e s.k (b-s.M+d i) ≤ tan (u i) (s.M-d i) ∧
        F s.e s.k (b-s.M+d (i+1)) ≤ tan (u i) (s.M-d (i+1))) :
    ∃ P : Fin n→QStrip.Probe, (∀i,(P i).Admissible) ∧ QStrip.feasible P s.e (s.k/32) := by
  classical
  choose P valid line using fun i => attained_tangent (cert i).1
  refine ⟨P,valid,from_coverage s P valid ?_⟩
  intro x hx hx'
  obtain ⟨i,lt,g,h⟩ := find_piece d n hn (d0 ▸ hx) (dn ▸ hx')
  let j : Fin n := ⟨i,lt⟩
  obtain ⟨_,dd,ee,ff,gg⟩ := cert j
  have hp : 0<b-s.M+d j := by linarith only [s.right,dd,show a<b by norm_num]
  refine ⟨j,?_⟩
  exact (cover_piece s hp ee g h ff gg).trans (by rw [line]; exact le_abs_self _)

theorem incompatible (s : Domain) {x y h1 h2 u : ℝ} (p : QStrip.Probe) (hp : p.Admissible)
    (sign_range : (16/3)*(y-x)<2*(3/5)) (h1p : 3/5≤h1) (h2p : 3/5≤h2)
    (wu : |u|≤2/5) (zL : x<s.M-T u) (zR : s.M-T u<y)
    (obstruction : (y-(s.M-T u))*h1+((s.M-T u)-x)*h2 > (y-x)*D u)
    (p1 : h1≤|p.resp (s.M-x)|) (p2 : h2≤|p.resp (s.M-y)|) : False := by
  have width : (16/3)*|s.M-x-(s.M-y)|<2*(3/5) := by
    rw [show s.M-x-(s.M-y)=y-x by ring,abs_of_nonneg (by linarith)]
    exact sign_range
  let z := s.M-T u
  have lb : 0≤y-z := (sub_pos.mpr zR).le
  have rb : 0≤z-x := (sub_pos.mpr zL).le
  have lr : 0≤y-x := by linarith
  have ident : (y-z)*p.resp (s.M-x)+(z-x)*p.resp (s.M-y)=(y-x)*p.resp (T u) := by unfold Probe.resp; dsimp [z]; ring
  have ub : |p.resp (T u)| ≤ D u := (attained_absolute wu).2 ⟨p,hp,rfl⟩
  rcases physical_common_sign p hp h1p h2p width p1 p2 with ⟨i,j⟩|⟨i,j⟩
  · linarith only [mul_le_mul_of_nonneg_left i lb,mul_le_mul_of_nonneg_left j rb,ident,obstruction,
       mul_le_mul_of_nonneg_left (abs_le.mp ub).2 lr]
  · linarith only [mul_le_mul_of_nonneg_left i lb,mul_le_mul_of_nonneg_left j rb,ident,obstruction,
       mul_le_mul_of_nonneg_left (abs_le.mp ub).1 lr]

theorem pack_real (s : Domain) (n : ℕ) (x h : Fin n→ℝ)
    (width : (16/3)*(s.M-s.l)<2*(3/5))
    (pts : ∀ i, 0<x i ∧ x i<s.M-s.l ∧ 3/5≤h i ∧ h i≤F s.e s.k (b-s.M+x i))
    (cert : ∀ i j : Fin n, i<j → ∃ u : ℝ, |u|≤2/5 ∧ x i<s.M-T u ∧ s.M-T u<x j ∧
      (x j-(s.M-T u))*h i+((s.M-T u)-x i)*h j > (x j-x i)*D u) :
    ∀ m (P : Fin m→QStrip.Probe), (∀j,(P j).Admissible) → QStrip.feasible P s.e (s.k/32) → n≤m := by
  classical
  intro m P valid hf
  choose mark meet using fun i => source_coverage s P hf (pts i).1 (pts i).2.1
  have dist {i j : Fin n} (hij : i<j) : mark i≠mark j := by
    obtain ⟨u,uu,za,zb,ex⟩ := cert i j hij
    intro same
    have pd := (pts j).2.2.2.trans (meet j); rw [←same] at pd
    exact incompatible s (P (mark i)) (valid _) (by linarith only [width,(pts i).1,(pts j).2.1])
      (pts i).2.2.1 (pts j).2.2.1 uu za zb ex ((pts i).2.2.2.trans (meet i)) pd
  have inj : Function.Injective mark := by
    intro i j d; by_contra! h
    rcases lt_or_gt_of_ne h with g|g
    · exact dist g d
    · exact dist g d.symm
  simpa using Fintype.card_le_of_injective mark inj
end
end QStrip.Cert
