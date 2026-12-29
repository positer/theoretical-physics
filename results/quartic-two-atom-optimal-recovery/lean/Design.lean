import Dual
open SACQ SACQHardware SACQClosed SACQBranch
noncomputable section
namespace SACQOuter
def Dn (t : ℝ) := ell t*(3/2-ell t)+rho t*(3/2-rho t)
theorem widths {t : ℝ} (t0 : 0<t) (t1 : t<1) :
    0<ell t ∧ ell t<3/2 ∧ 0<rho t ∧ rho t<3/2 ∧ 0<Dn t ∧
    0<s t ∧ s t≤40/63 ∧ ell t-rho t=s t*Dn t := by
  have de : 0<3+4*t := by linarith
  have dr : 0<7-4*t := by linarith
  have en : 0<ell t := by unfold ell; positivity
  have rn : 0<rho t := by unfold rho; positivity
  have eu : ell t<3/2 := by unfold ell; apply (div_lt_iff₀ (by positivity)).mpr; linarith
  have ru : rho t<3/2 := by unfold rho; apply (div_lt_iff₀ (by positivity)).mpr; linarith
  have q:=sq_nonneg (t-1/2)
  have d : 0<29-16*t*(1-t) := by nlinarith only [q]
  have a:=mul_nonneg t0.le (sub_nonneg.mpr t1.le)
  have n : 0<21+16*t*(1-t) := by linarith only [a]
  refine ⟨en,eu,rn,ru,add_pos (mul_pos en (sub_pos.mpr eu)) (mul_pos rn (sub_pos.mpr ru)),
    by unfold s; positivity,?_,?_⟩
  · unfold s; apply (div_le_iff₀ (by positivity)).mpr; nlinarith only [q]
  · unfold ell rho s Dn; unfold ell rho
    field_simp [de.ne',dr.ne',d.ne']; ring_nf
    field_simp [show 7-t*4≠0 by linarith,show 29-t*16+t^2*16≠0 by nlinarith only [d]]; ring

theorem objectiveDifference (t B A : ℝ) :
    4*(Cl t B A-Cr t B A)=(ell t-rho t)*B-Dn t*A := by unfold Cl Cr Dn; ring
theorem slope {v t : ℝ} {x : ℝ} (xp : 0<x) (xu : x≤1/3)
    (eq : 2*x=s t*U x) (v0 : 0≤v) (vx : v≤x) (sp : 0<s t) (su : s t≤40/63) :
    0<zB v ∧ zA v≤s t*zB v ∧ 3*zA v/2<zB v := by
  have vu:=vx.trans xu
  have hc:=(zvalid v0 vu).2.1
  have v2:=pow_le_pow_left₀ v0 vu 2
  have U0 : 0<U v := by unfold U; exact mul_pos (by positivity) (by nlinarith only [v2])
  have Bu : zB v=4*U v/zc v := by unfold zB z3 U; ring
  have Au : zA v=8*v/zc v := rfl
  have vxs:=pow_le_pow_left₀ v0 vx 2
  have vxf:=pow_le_pow_left₀ v0 vx 4
  have ui : U x ≤ U v := by unfold U; nlinarith only [vxs,vxf]
  have a:=mul_le_mul_of_nonneg_left ui sp.le
  have bpos : 0<zB v := by rw [Bu]; positivity
  have up : zA v ≤ s t*zB v := by
    rw [Bu,Au,mul_div_assoc']
    apply (div_le_div_iff_of_pos_right hc).mpr
    linarith only [vx,eq,a]
  exact ⟨bpos,up,by nlinarith only [up,mul_le_mul_of_nonneg_right su bpos.le,bpos]⟩

theorem slopeExact {v t : ℝ} (eq : 2*v=s t*U v) : zA v=s t*zB v := by
  unfold zA zB z3 z4
  rw [show s t*(4*(v^2+1)*(1-3*v^2)/zc v) = 4*(s t*U v)/zc v by unfold U; ring,←eq]; ring

theorem mixExists {t v : ℝ} (lp : 0<ell t) (rp : 0<rho t)
    (lo : ell t-3/2<W v) (hi : W v≤3/2-rho t) :
    ∃ l : ℝ, 0≤l ∧ l≤1 ∧ 0≤weight t l ∧ balance t l v := by
  let a:=ell t*(W v-(ell t-3/2))
  let b:=rho t*((3/2-rho t)-W v)
  have ap : 0<a := mul_pos lp (sub_pos.mpr lo)
  have bp : 0≤b := mul_nonneg rp.le (sub_nonneg.mpr hi)
  have den : 0<a+b := add_pos_of_pos_of_nonneg ap bp
  let l:=b/(a+b)
  have l0:0≤l := div_nonneg bp den.le
  have lu:l≤1 := (div_le_one den).mpr (by linarith)
  refine ⟨l,l0,lu,add_nonneg (mul_nonneg l0 lp.le) (mul_nonneg (sub_nonneg.mpr lu) rp.le),?_⟩
  have rel : l*a=(1-l)*b := by dsimp [l]; field_simp [den.ne']; ring
  dsimp [a,b] at rel
  unfold balance weight
  linear_combination -rel

/-- Parameter x is the unique tied-chord parameter. v=x if its
support direction lies between the normals, otherwise v is the unique root
of W(v)=3/2-rho(t) on [0,x]. Both branches have a strictly monotone physical
attaining probe, while the upper bound excludes *every* physical hardware. -/
theorem optimalDesign {t : ℝ} (tp : 0<t) (tu : t<1) :
    ∃ x v : ℝ, x∈Set.Ioc (0:ℝ) (1/3) ∧ 2*x=s t*U x ∧
    0≤v ∧ v≤x ∧
    ((W x≤3/2-rho t ∧ v=x) ∨ (3/2-rho t<W x ∧ W v=3/2-rho t)) ∧
    (∀ c d e B A : ℝ, hw c d e B A → margin B A t≤margin (zB v) (zA v) t) ∧
    (∀ ε : ℝ, 0≤ε → (achievable ε (t/63) ↔ 2*ε≤margin (zB v) (zA v) t)) := by
  obtain ⟨lp,lu,rp,ru,dp,sp,su,eqw⟩ := widths tp tu
  obtain ⟨x,⟨ix,eq⟩,_⟩:=existsUniqueParameter t tp.le tu.le
  have xp:=ix.1
  have xu:=ix.2
  by_cases le : W x≤3/2-rho t
  · obtain ⟨bp,_,strict⟩:=slope xp xu eq xp.le le_rfl sp su
    obtain ⟨l,l0,l1,wt,bal⟩:=mixExists lp rp (v:=x)
      (by
        have wx:0≤W x := by unfold W; positivity
        linarith only [lu,wx]) le
    have dif:=objectiveDifference t (zB x) (zA x)
    have zero : (ell t-rho t)*zB x-Dn t*zA x=0 := by rw [eqw,slopeExact eq]; ring
    rw [zero] at dif
    have E : Cl t (zB x) (zA x)=Cr t (zB x) (zA x) := by linarith only [dif]
    refine ⟨x,x,ix,eq,xp.le,le_rfl,Or.inl ⟨le,rfl⟩,?_,?_⟩
    · apply dominates t l x l0 l1 wt bal xp.le xu
      rw [repr,E,min_self]; ring
    intro ε he
    apply outerCertificate t l x ε tp tu he l0 l1 wt bal xp.le xu strict
    rw [repr,E,min_self]; ring
  · have hi : 3/2-rho t<W x := lt_of_not_ge le
    have cont : Continuous W := by unfold W; fun_prop
    have w0 : W 0=0 := by norm_num [W]
    obtain ⟨v,⟨vp,vx⟩,ev⟩:=intermediate_value_Icc xp.le cont.continuousOn
      (show 3/2-rho t∈Set.Icc (W 0) (W x) from ⟨by rw [w0]; linarith only [ru],hi.le⟩)
    have ev' : W v=3/2-rho t := ev
    obtain ⟨bp,slo,strict⟩:=slope xp xu eq vp vx sp su
    have dif:=objectiveDifference t (zB v) (zA v)
    rw [eqw] at dif
    have right : Cr t (zB v) (zA v) ≤ Cl t (zB v) (zA v) := by
      nlinarith only [dif,mul_le_mul_of_nonneg_left slo dp.le]
    refine ⟨x,v,ix,eq,vp,vx,Or.inr ⟨hi,ev'⟩,?_,?_⟩
    · apply dominates t 0 v (by norm_num) (by norm_num) (by simpa [weight] using rp.le)
        (by simp [balance,weight,ev']) vp (vx.trans xu)
      rw [repr,min_eq_right right]; ring
    intro ε he
    apply outerCertificate t 0 v ε tp tu he (by norm_num) (by norm_num)
      (by simpa [weight] using rp.le) (by simp [balance,weight,ev'])
      vp (vx.trans xu) strict
    rw [repr,min_eq_right right]; ring
#print axioms widths
#print axioms objectiveDifference
#print axioms slope
#print axioms slopeExact
#print axioms mixExists
#print axioms optimalDesign
end SACQOuter
