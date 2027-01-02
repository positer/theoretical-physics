import NTag.NAngleLinear
import NTag.NResRotation
namespace NTag.Qutrit.Res.Coh
noncomputable section
open scoped BigOperators ComplexConjugate
def rot (R:ℝ) := Matrix.diagonal (rotPhase R)
def diagD := Matrix.diagonal diagPhase
def cis (t:ℝ):ℂ:=Complex.exp ((t:ℂ)*Complex.I)
def theta (R:ℝ):ℝ:=2*Real.pi/3-R
def pop {r} (ψ:Matrix I3 (Fin r) ℂ) (i:I3) := ∑ a,Sq (ψ i a)
theorem pop_nonneg {r} (ψ:Matrix I3 (Fin r) ℂ) (i:I3):0≤pop ψ i := Finset.sum_nonneg fun _ _=>Complex.normSq_nonneg _
theorem cis_unit (t:ℝ): Sq (cis t)=1 := by
  rw [Sq,Complex.normSq_eq_norm_sq];simp [cis]
theorem cis_conj (t:ℝ):star (cis t)=cis (-t) := by
  rw [Complex.star_def,cis,cis,←Complex.exp_conj]; simp
theorem cis_mul (s t:ℝ):cis s*cis t=cis (s+t) := by simp [cis,add_mul,Complex.exp_add]
theorem cis_re (t:ℝ):(cis t).re=Real.cos t := by simp [cis,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
theorem rot_unit (R:ℝ) (i:I3):Sq (rotPhase R i)=1:= by
  fin_cases i
  · exact cis_unit (-R)
  · norm_num [rotPhase,Sq]
  · exact cis_unit R
theorem diag_en {r} (w:I3→ℂ) (hw:∀i,Sq (w i)=1) (ψ:Matrix I3 (Fin r) ℂ):
  en (vec (Matrix.diagonal w*ψ))=frob ψ := by simp [en_vec,frob,Matrix.diagonal_mul,map_mul,hw]
theorem ov_diag {r} (u v:I3→ℂ) (ψ:Matrix I3 (Fin r) ℂ):
 ov (vec (Matrix.diagonal u*ψ)) (vec (Matrix.diagonal v*ψ))=∑ i,(u i*star (v i))*(pop ψ i:ℂ) := by
  simp only [ov,vec,Fintype.sum_prod_type,Matrix.diagonal_mul,star_mul',pop,Complex.ofReal_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro a _
  rw [←Complex.mul_conj];simp only [Complex.star_def];ring
theorem phase_formula (R:ℝ)(i:I3) : omega*(rotPhase R i*star (diagPhase i)) =
 (![cis (theta R),1,cis (-theta R)]:I3→ℂ) i := by
  have hr:cis (2*Real.pi/3)=omega:=exp_at_res
  have hu :omega * star omega = 1:=by rw [Complex.star_def,Complex.mul_conj]; exact_mod_cast phase_unit 1
  have h2:omega*omega=star omega:=by
    apply Complex.ext <;> norm_num [omega,Complex.star_def,Complex.mul_re,Complex.mul_im] <;> nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ)≤3)]
  fin_cases i
  · change omega*(cis (-R)*star 1)=cis (theta R)
    rw [star_one,mul_one,←hr,cis_mul];rfl
  · change omega*(1*star omega)=(1:ℂ);simpa using hu
  · change omega*(cis R*star (star omega))=cis (-theta R)
    rw [star_star,show omega*(cis R*omega)=cis R*(omega*omega) by ring,h2,←hr,cis_conj,cis_mul];congr 1;unfold theta;ring
def moment (θ:ℝ) (w:I3→ℝ):ℂ := cis θ*(w 0:ℂ)+(w 1:ℂ)+cis (-θ)*(w 2:ℂ)
theorem overlap_moment {r} (R:ℝ) (ψ:Matrix I3 (Fin r) ℂ):
 omega*ov (vec (rot R*ψ)) (vec (diagD*ψ))=moment (theta R) (pop ψ) := by
  rw [rot,diagD,ov_diag,Finset.mul_sum];simp_rw [←mul_assoc omega (rotPhase R _ * star (diagPhase _)),phase_formula];simp [Fin.sum_univ_three,moment]
theorem moment_lower (θ:ℝ) (w:I3→ℝ) (hn:∀ i,0≤w i) (hs:∑ i,w i=1):
 (max (Real.cos θ) 0)^2 ≤ Sq (moment θ w) := by
  have hr:(moment θ w).re=Real.cos θ*(w 0+w 2)+w 1 :=by
    simp [moment,Complex.mul_re,cis_re]; ring
  have hsum:w 0+w 1+w 2=1:=by simpa [Fin.sum_univ_three] using hs
  rcases le_total (Real.cos θ) 0 with h|h
  · simpa only [max_eq_right h,zero_pow (by decide : 2 ≠ 0)] using Complex.normSq_nonneg (moment θ w)
  · rw [max_eq_left h,Complex.normSq_apply]; rw [hr];have H:Real.cos θ≤Real.cos θ*(w 0+w 2)+w 1:=by
       nlinarith [mul_nonneg (hn 1) (sub_nonneg.mpr (Real.cos_le_one θ)),congrArg (fun t:ℝ=>Real.cos θ*t) hsum]
    nlinarith [mul_self_le_mul_self h H,sq_nonneg (moment θ w).im]
def value (θ:ℝ):ℝ:=(1+Real.sqrt (4-3*(max (Real.cos θ) 0)^2))/3
theorem val_props (θ:ℝ):0<value θ ∧ (1-value θ)*(1+3*value θ)=(max (Real.cos θ) 0)^2 := by
  have h : (max (Real.cos θ) 0)^2≤1:=by
    have :=max_le (Real.cos_le_one θ) (by norm_num: (0:ℝ)≤1)
    nlinarith [sq_nonneg (1-max (Real.cos θ) 0),mul_self_le_mul_self (le_max_right _ _) this]
  have H:=Real.sq_sqrt (show 0≤4-3*(max (Real.cos θ) 0)^2 by linarith)
  constructor
  · unfold value;positivity
  · unfold value;nlinarith
theorem pair_upper {r} (R:ℝ) (ψ φ:Matrix I3 (Fin r) ℂ) (hψ:frob ψ=1):
 Sq (amplitude (rot R) ψ φ)-Sq (amplitude diagD ψ φ)/3≤value (theta R)*frob φ := by
  have m:=moment_lower (theta R) (pop ψ) (pop_nonneg ψ) hψ
  rw [←overlap_moment] at m
  have hω : Sq omega=1:=phase_unit 1
  simp only [map_mul,hω,one_mul] at m
  have k:=val_props (theta R)
  simpa only [amplitude,en_vec] using two_vec_upper (vec (rot R*ψ)) (vec (diagD*ψ)) (vec φ)
    ((diag_en _ (rot_unit R) _).trans hψ) ((diag_en _ phase_unit _).trans hψ) _ k.1 (k.2.le.trans m)
end
end NTag.Qutrit.Res.Coh
