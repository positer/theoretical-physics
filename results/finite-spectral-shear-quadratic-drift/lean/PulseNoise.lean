import PulseDecode
noncomputable section
namespace PulseLC
open PhaseLC RetainedLC SignedLC ClockLC

/-- Sharp cone half-angle for a perturbation disk about 1. Algebraic tangent
identity, not an assumption about errors in arg. -/
theorem disk_angle (w : ℂ) (r : ℝ) (hr : r<1) (he : ‖w-1‖ ≤ r) :
    w ≠ 0 ∧ |w.arg| ≤ Real.arcsin r := by
  have hr0 : 0≤r := le_trans (norm_nonneg _) he
  have hn : w ≠ 0 := by
    intro hw; subst w; norm_num at he; linarith
  have hp := norm_pos_iff.mpr hn
  have hre : 0 ≤ w.re := by
    have hh := Complex.abs_re_le_norm (w-1)
    simp only [Complex.sub_re,Complex.one_re] at hh
    have := (abs_le.mp (hh.trans he)).1
    linarith
  have geom : w.im^2 ≤ ‖w‖^2*‖w-1‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,sub_zero]
    nlinarith only [sq_nonneg (w.re*w.re+w.im*w.im-w.re)]
  have gs : |w.im| ≤ ‖w‖*‖w-1‖ := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    simpa only [sq_abs,mul_pow] using geom
  have hg : |w.im/‖w‖| ≤ r := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact gs.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left he (le_of_lt hp))
  rw [Complex.arg_of_re_nonneg hre,abs_le]
  exact ⟨hn,by simpa only [Real.arcsin_neg] using Real.arcsin_le_arcsin (abs_le.mp hg).1,
    Real.arcsin_le_arcsin (abs_le.mp hg).2⟩

theorem relative_polar (z y : ℂ) (v η : ℝ) (hη : 0 ≤ η) (hlt : η<v)
    (hz : v ≤ ‖z‖) (he : ‖y-z‖ ≤ η) :
    ∃ r : ℝ, ∃ θ : ℝ, 0<r ∧ |θ| ≤ Real.arcsin (η/v) ∧ y = z*(r:ℂ)*cis θ := by
  have vp : 0<v := lt_of_le_of_lt hη hlt
  have zp : 0<‖z‖ := lt_of_lt_of_le vp hz
  have zne : z≠0 := norm_pos_iff.mp zp
  have hw : ‖y/z - 1‖ ≤ η/v := by
    rw [show y/z-1=(y-z)/z by field_simp, norm_div]
    exact div_le_div₀ hη he vp hz
  obtain ⟨wn,wa⟩ := disk_angle (y/z) (η/v) ((div_lt_one vp).mpr hlt) hw
  refine ⟨‖y/z‖,(y/z).arg,norm_pos_iff.mpr wn,wa,?_⟩
  rw [mul_assoc,show (‖y/z‖:ℂ)*cis (y/z).arg = y/z from Complex.norm_mul_exp_arg_mul_I _]
  field_simp

/-- The three shot/reference pairs remain six independent complex samples. -/
structure Six (K : Type*) where
  a : K
  b : K
  c : K
  d : K
  e : K
  f : K

def pick (Y : Measured) (m : Mode) (l : ℤ) (c : Mode) : Six ℂ :=
  ⟨Y 0 m l c,Y 0 m l (0,0),Y 1 m l c,Y 1 m l (0,0),Y 2 m l c,Y 2 m l (0,0)⟩
def cur6 (z : Six ℂ) := z.a / z.b * (z.e/z.f) / (z.c/z.d)^2
def err6 (z : Six ℝ) := z.a-z.b+z.e-z.f-2*z.c+2*z.d

theorem pick_actual (Y : Measured) (m : Mode) (l : ℤ) (c : Mode) :
    cur6 (pick Y m l c) = curvature Y m l c := rfl

theorem form_div (x y : ℝ) : cis x / cis y = cis (x-y) := by
  apply (div_eq_iff (cis_ne _)).2
  rw [← cis_add,sub_add_cancel]

theorem form_sq (x : ℝ) : (cis x)^2 = cis (2*x) := by
  rw [pow_two,← cis_add]; congr 1; ring

theorem cur6_scale (z r w : Six ℂ) (hr : w.a=z.a*r.a ∧ w.b=z.b*r.b ∧ w.c=z.c*r.c ∧
    w.d=z.d*r.d ∧ w.e=z.e*r.e ∧ w.f=z.f*r.f) : cur6 w = cur6 z * cur6 r := by
  rcases hr with ⟨ha,hb,hc,hd,he,hf⟩
  simp only [cur6,ha,hb,hc,hd,he,hf,div_eq_mul_inv,mul_inv_rev,mul_pow,inv_pow]
  ring

theorem coherent_angles (z : Six ℝ) :
    cur6 ⟨cis z.a,cis z.b,cis z.c,cis z.d,cis z.e,cis z.f⟩ = cis (err6 z) := by
  simp only [cur6,form_div,form_sq,← cis_add]; congr 1; unfold err6; ring

def sixAll {K : Type*} (P : K→Prop) (z : Six K) :=
  P z.a ∧ P z.b ∧ P z.c ∧ P z.d ∧ P z.e ∧ P z.f
def sixPair {K L : Type*} (P : K→L→Prop) (z : Six K) (w : Six L) :=
  P z.a w.a ∧ P z.b w.b ∧ P z.c w.c ∧ P z.d w.d ∧ P z.e w.e ∧ P z.f w.f

theorem eight_weights (x : Six ℝ) (s : ℝ) (h : sixAll (fun θ => |θ|≤s) x) : |err6 x| ≤ 8*s := by
  rcases h with ⟨ha,hb,hc,hd,he,hf⟩
  obtain ⟨al,au⟩ := abs_le.mp ha
  obtain ⟨bl,bu⟩ := abs_le.mp hb
  obtain ⟨cl,cu⟩ := abs_le.mp hc
  obtain ⟨dl,du⟩ := abs_le.mp hd
  obtain ⟨el,eu⟩ := abs_le.mp he
  obtain ⟨fl,fu⟩ := abs_le.mp hf
  apply abs_le.mpr; unfold err6; constructor <;> linarith

def polar6 (r θ : Six ℝ) : Six ℂ :=
  ⟨r.a*cis θ.a,r.b*cis θ.b,r.c*cis θ.c,r.d*cis θ.d,r.e*cis θ.e,r.f*cis θ.f⟩

theorem cur6_polar (r θ : Six ℝ) (h : sixAll (0<·) r) :
    ∃ κ : ℝ, 0<κ ∧ cur6 (polar6 r θ) = (κ:ℂ)*cis (err6 θ) := by
  rcases h with ⟨ha,hb,hc,hd,he,hf⟩
  let R : Six ℂ := ⟨r.a,r.b,r.c,r.d,r.e,r.f⟩
  let C : Six ℂ := ⟨cis θ.a,cis θ.b,cis θ.c,cis θ.d,cis θ.e,cis θ.f⟩
  have E := cur6_scale R C (polar6 r θ) ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  rw [show cur6 C = cis (err6 θ) from coherent_angles θ] at E
  let κ := r.a/r.b*(r.e/r.f)/(r.c/r.d)^2
  have H : cur6 R=(κ:ℂ) := by simp [R,κ,cur6]
  rw [H] at E
  exact ⟨κ,by dsimp [κ]; positivity,E⟩

/-- Sharp single-sample angle bound transferred through the nonlinear raw
six-sample quotient. The margin protects against principal-branch wrapping. -/
theorem six_angle_estimate (z y : Six ℂ) (φ κ v η : ℝ) (hη : 0≤η) (hlt : η<v)
    (vis : sixAll (fun x => v≤‖x‖) z) (noise : sixPair (fun x y => ‖y-x‖≤η) z y)
    (phase : cur6 z = cis φ) (margin : |φ| ≤ Real.pi-κ)
    (safe : 8*Real.arcsin (η/v)<κ) : |(cur6 y).arg-φ| ≤ 8*Real.arcsin (η/v) := by
  rcases vis with ⟨va,vb,vc,vd,ve,vf⟩; rcases noise with ⟨na,nb,nc,nd,ne,nf⟩
  obtain ⟨ra,aa,rpa,pa,ea⟩ := relative_polar _ _ _ _ hη hlt va na
  obtain ⟨rb,ab,rpb,pb,eb⟩ := relative_polar _ _ _ _ hη hlt vb nb
  obtain ⟨rc,ac,rpc,pc,ec⟩ := relative_polar _ _ _ _ hη hlt vc nc
  obtain ⟨rd,ad,rpd,pd,ed⟩ := relative_polar _ _ _ _ hη hlt vd nd
  obtain ⟨re,ae,rpe,pe,ee⟩ := relative_polar _ _ _ _ hη hlt ve ne
  obtain ⟨rf,af,rpf,pf,ef⟩ := relative_polar _ _ _ _ hη hlt vf nf
  let R : Six ℝ := ⟨ra,rb,rc,rd,re,rf⟩
  let A : Six ℝ := ⟨aa,ab,ac,ad,ae,af⟩
  have H := cur6_scale z (polar6 R A) y ⟨by simpa [R,A,polar6,mul_assoc] using ea,
    by simpa [R,A,polar6,mul_assoc] using eb,by simpa [R,A,polar6,mul_assoc] using ec,
    by simpa [R,A,polar6,mul_assoc] using ed,by simpa [R,A,polar6,mul_assoc] using ee,
    by simpa [R,A,polar6,mul_assoc] using ef⟩
  obtain ⟨K,hK,F⟩ := cur6_polar R A ⟨rpa,rpb,rpc,rpd,rpe,rpf⟩
  have bound := eight_weights A (Real.arcsin (η/v)) ⟨pa,pb,pc,pd,pe,pf⟩
  have inside : φ+err6 A ∈ Set.Ioc (-Real.pi) Real.pi := by
    obtain ⟨al,au⟩ := abs_le.mp bound
    obtain ⟨bl,bu⟩ := abs_le.mp margin
    constructor <;> linarith
  rw [H,phase,F,show cis φ*((K:ℂ)*cis (err6 A)) = (K:ℂ)*cis (φ+err6 A) by rw [cis_add]; ring,
    Complex.arg_real_mul _ hK,arg_cis inside,add_sub_cancel_left]
  exact bound

end PulseLC
