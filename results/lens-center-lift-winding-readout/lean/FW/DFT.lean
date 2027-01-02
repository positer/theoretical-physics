import FW.Nine
set_option autoImplicit false
noncomputable section
open Complex
namespace FW
def η : ℂ := ζ^3
def ω : ℂ := ζ^5
theorem eta_re_pos : 0<η.re := by
  rw [η,phase_re]; apply Real.cos_pos_of_mem_Ioo
  constructor <;> norm_num <;> linarith [Real.pi_pos]
theorem root_nn (a:ℕ) : ζ^a≠0 := by
  intro h; have hn : ‖ζ^a‖=1 := by simp [norm_pow,root_unit]
  rw [h,norm_zero] at hn; norm_num at hn
theorem omega_sum : 1+ω+ω^2=0 := by
  have h : ω^3=1 := by rw [ω,←pow_mul,root_reduce]; norm_num
  have hu : ω ≠ 1 := by intro hh; exact (by decide : ¬ 15∣5) ((primitive.pow_eq_one_iff_dvd _).mp hh)
  have hz : (ω-1)*(1+ω+ω^2)=0 := by linear_combination h
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hu)
theorem dft3 (a b c:ℂ) (h0:a+b+c=0) (h1:a+ω*b+ω^2*c=0) (h2:a+ω^2*b+ω*c=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have hn : ω ≠ ω^2 := by intro hh; rw [ω,←pow_mul] at hh; exact (by decide : ¬ 5%15=(5*2)%15) ((root_mod _ _).mp hh)
  have hbc : (ω-ω^2)*(b-c)=0 := by linear_combination h1-h2
  have bc := sub_eq_zero.mp ((mul_eq_zero.mp hbc).resolve_left (sub_ne_zero.mpr hn))
  subst c
  have hb : b=0 := by linear_combination (h0-h1+b*omega_sum)/3
  simp_all
def row (a b c:ℝ) : ℂ := a+η*b+η^2*c
theorem row_zero (a b c:ℝ) (aa:0≤a) (bb:0≤b) (cc:0≤c) (hz:row a b c=0) : a+b+c=0 := by
  have hu : η*star η=1 := conj_eq_inv η (by simp [η,norm_pow,root_unit])
  have h : (star η)*(a:ℂ)+(b:ℂ)+η*(c:ℂ)=0 := by
    unfold row at hz; linear_combination (star η)*hz - (b+η*c)*hu
  have hr := congrArg re h
  simp [mul_re] at hr
  have hcond := eta_re_pos
  have hzero : η.re*(a+c)=0 := by nlinarith [mul_nonneg hcond.le (add_nonneg aa cc)]
  have hac := (mul_eq_zero.mp hzero).resolve_left hcond.ne'
  nlinarith [hzero]
def poly (p:Fin 9→ℝ) (a:ℕ) : ℂ := ∑ k,(p k:ℂ)*ζ^(a*k.val)
def A0 (p:Fin 9→ℝ) := row (p 0) (p 3) (p 6)
def A1 (p:Fin 9→ℝ) := ζ * row (p 1) (p 4) (p 7)
def A2 (p:Fin 9→ℝ) := ζ^2 * row (p 2) (p 5) (p 8)
theorem poly1 (p:Fin 9→ℝ) : poly p 1=A0 p+A1 p+A2 p := by
  simp [poly,A0,A1,A2,row,η,Fin.sum_univ_succ]; ring
theorem poly6 (p:Fin 9→ℝ) : poly p 6=A0 p+ω^1*A1 p+ω^2*A2 p := by
  simp [poly,A0,A1,A2,row,η,ω,Fin.sum_univ_succ]
  ring_nf
  rw [show ζ^15 = ζ^0 from (root_mod _ _).mpr rfl,
       show ζ^18 = ζ^3 from (root_mod _ _).mpr rfl,
       show ζ^24 = ζ^9 from (root_mod _ _).mpr rfl,
       show ζ^30 = ζ^0 from (root_mod _ _).mpr rfl,
       show ζ^36 = ζ^6 from (root_mod _ _).mpr rfl,
       show ζ^42 = ζ^12 from (root_mod _ _).mpr rfl,
       show ζ^48 = ζ^3 from (root_mod _ _).mpr rfl]
  ring
theorem poly11 (p:Fin 9→ℝ) : poly p 11=A0 p+ω^2*A1 p+ω^1*A2 p := by
  simp [poly,A0,A1,A2,row,η,ω,Fin.sum_univ_succ]
  ring_nf
  rw [show ζ^17 = ζ^2 from (root_mod _ _).mpr rfl,
       show ζ^22 = ζ^7 from (root_mod _ _).mpr rfl,
       show ζ^33 = ζ^3 from (root_mod _ _).mpr rfl,
       show ζ^44 = ζ^14 from (root_mod _ _).mpr rfl,
       show ζ^55 = ζ^10 from (root_mod _ _).mpr rfl,
       show ζ^66 = ζ^6 from (root_mod _ _).mpr rfl,
       show ζ^77 = ζ^2 from (root_mod _ _).mpr rfl,
       show ζ^88 = ζ^13 from (root_mod _ _).mpr rfl]
  ring
theorem no_distribution (p:Fin 9→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (h0:poly p 1=0) (h1:poly p 6=0) (h2:poly p 11=0) : False := by
  rw [poly1] at h0; rw [poly6,pow_one] at h1; rw [poly11,pow_one] at h2
  obtain ⟨hA,hB,hC⟩:=dft3 _ _ _ h0 h1 h2
  have hR := row_zero _ _ _ (hp 0) (hp 3) (hp 6) hA
  have zz : ζ≠0 := by simpa using root_nn 1
  have hS := row_zero _ _ _ (hp 1) (hp 4) (hp 7) ((mul_eq_zero.mp hB).resolve_left zz)
  have hT := row_zero _ _ _ (hp 2) (hp 5) (hp 8) ((mul_eq_zero.mp hC).resolve_left (root_nn 2))
  simp [Fin.sum_univ_succ] at hs; linarith
end FW
