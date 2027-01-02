import NTag.NAngleFilter
namespace NTag.Qutrit.Res.Coh
noncomputable section
open scoped BigOperators ComplexConjugate
variable {K : Type*} [Fintype K]
theorem ov_second_diff (u v x:K→ℂ) (b:ℂ):ov x (fun i=>u i-b*v i)=ov x u-star b*ov x v := by
  simp only [ov,star_sub,star_mul',mul_sub,Finset.sum_sub_distrib,Finset.mul_sum];congr 1;apply Finset.sum_congr rfl;intros;ring
def residual {r} (R:ℝ) (ψ:Matrix I3 (Fin r) ℂ) : Matrix I3 (Fin r) ℂ :=
 let u:=rot R*ψ;let v:=diagD*ψ;let L:=value (theta R)
 let c:=ov (vec u) (vec v);let b:=c/((1+3*L:ℝ):ℂ)
 fun i j=>u i j-b*v i j
theorem residual_eqs {r} (R:ℝ) (ψ:Matrix I3 (Fin r) ℂ) (hψ:frob ψ=1)
 (hm:Sq (moment (theta R) (pop ψ))=(max (Real.cos (theta R)) 0)^2):
 let L:=value (theta R);let x:=residual R ψ
 Sq (amplitude (rot R) ψ x)-Sq (amplitude diagD ψ x)/3=L*frob x ∧ 0<frob x := by
  let u:=vec (rot R*ψ);let v:=vec (diagD*ψ);let L:=value (theta R);let d:ℝ:=1+3*L
  let c:=ov u v;let b:=c/(d:ℂ);let x:=fun i=>u i-b*v i
  have hu:en u=1 := (diag_en _ (rot_unit R) _).trans hψ
  have hv:en v=1 := (diag_en _ phase_unit _).trans hψ
  have hL : 0<L := (val_props _).1
  have hd : 0<d := by dsimp [d];linarith
  have hs: Sq c=(1-L)*d := by
    rw [←overlap_moment,map_mul,show Sq omega=1 from phase_unit 1,one_mul] at hm
    exact hm.trans (val_props _).2.symm
  have hc: c * star b = ((1-L:ℝ):ℂ) := by
    simp only [b,star_div₀,Complex.star_def,Complex.conj_ofReal,←mul_div_assoc,Complex.mul_conj]
    apply (div_eq_iff (by exact_mod_cast hd.ne':(d:ℂ)≠0)).2;exact_mod_cast hs
  have hb : Sq b=Sq c/d^2 := by simp [b,map_div₀,Complex.normSq_ofReal,pow_two]
  have hu' : ov u x=(L:ℂ) := by
    change ov u (fun i=>u i-b*v i)=_;rw [ov_second_diff,self_ov,hu]
    change _-star b*c=_;rw [mul_comm (star b),hc];push_cast;ring
  have hv' : ov v x = (3*L:ℝ)*star b := by
    change ov v (fun i=>u i-b*v i)=_;rw [ov_second_diff,self_ov,hv,ov_rev u v]
    change star c-star b*(1:ℝ)=_
    have hcb : c=(d:ℂ)*b := by dsimp [b];field_simp [hd.ne']
    have ht:=congrArg star hcb
    rw [star_mul'] at ht
    rw [ht]
    simp only [Complex.star_def,Complex.conj_ofReal]
    dsimp [d];push_cast;ring
  have hx:en x=L-3*L*Sq b := by
    dsimp only [x]; rw [en_diff,hu,hv,mul_one];change 1+Sq b-2*(c*star b).re=_
    rw [hc,Complex.ofReal_re,hb,hs];field_simp [hd.ne'];dsimp [d];ring
  have H:0<en x := by
    have hh:=cauchy_ov u x;rw [hu,hu',Complex.normSq_ofReal,one_mul] at hh;nlinarith [sq_pos_of_pos hL]
  change Sq (ov u x)-Sq (ov v x)/3=L*frob (residual R ψ) ∧ 0<frob (residual R ψ)
  have hxv:en x=frob (residual R ψ):=en_vec (residual R ψ)
  rw [←hxv];refine ⟨?_,H⟩;rw [hu',hv',map_mul,Complex.normSq_ofReal,Complex.normSq_ofReal,hx]
  simp only [Complex.star_def,Complex.normSq_conj];ring
def flagInput {r} (w:I3→ℝ) (tag:I3→Fin r):Matrix I3 (Fin r) ℂ :=
 fun i j=>if tag i=j then (Real.sqrt (w i):ℂ) else 0
theorem flag_pop {r} (w:I3→ℝ) (tag:I3→Fin r) (hn:∀i,0≤w i) : pop (flagInput w tag)=w := by
  funext i;simp [pop,flagInput,apply_ite Sq,Complex.normSq_ofReal,←sq,Real.sq_sqrt (hn i)]
theorem flag_off {r} (R:ℝ) (w:I3→ℝ) (tag:I3→Fin r)
 (orth:∀i j,i≠j→tag i=tag j→w i=0 ∨ w j=0):
 off (xmat (flagInput w tag) (residual R (flagInput w tag)))=0 := by
  unfold off
  apply Finset.sum_eq_zero;intro i _
  apply Finset.sum_eq_zero;intro j _
  split
  · rfl
  next hn =>
   have HH:xmat (flagInput w tag) (residual R (flagInput w tag)) i j=0 := by
     rw [xmat_entry];apply Finset.sum_eq_zero;intro a _
     by_cases hi:tag i=a
     · by_cases hj:tag j=a
       · rcases orth i j hn (hi.trans hj.symm) with h|h <;> simp [residual,rot,diagD,Matrix.diagonal_mul,flagInput,h]
       · simp [residual,rot,diagD,Matrix.diagonal_mul,flagInput,hj]
     · simp [flagInput,hi]
   simp [HH,Sq]
theorem flagged_mem {r} (R:ℝ) (w:I3→ℝ) (tag:I3→Fin r)
 (hn:∀i,0≤w i) (h1:∑i,w i=1)
 (hm:Sq (moment (theta R) w)=(max (Real.cos (theta R)) 0)^2)
 (orth:∀i j,i≠j→tag i=tag j→w i=0 ∨ w j=0):
 value (theta R) ∈ TrueScores r 1 R := by
  let ψ:=flagInput w tag;let x:=residual R ψ
  have hw:pop ψ=w:=flag_pop w tag hn
  have hp:frob ψ=1 :=by change ∑i,pop ψ i=1;rw [hw,h1]
  have h:=residual_eqs R ψ hp (hw ▸ hm)
  change Sq (amplitude (rot R) ψ x)-Sq (amplitude diagD ψ x)/3=value (theta R)*frob x ∧ 0<frob x at h
  let z:ℂ:=((Real.sqrt (frob x))⁻¹:ℝ)
  have hz:Sq z*frob x=1 := by simp [z,Complex.normSq_ofReal,←sq,inv_pow,Real.sq_sqrt h.2.le,h.2.ne']
  have hφ:frob (z • x)=1:=(scale_frob z x).trans hz
  have hO:off (xmat ψ (z • x))=0:=by
    have H:xmat ψ (z • x) = star z • xmat ψ x := by simp [xmat,Matrix.conjTranspose_smul]
    have ho:off (star z • xmat ψ x)=Sq z*off (xmat ψ x):=by
      simp only [off,Matrix.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum,mul_ite,mul_zero,Complex.star_def,Complex.normSq_conj]
    rw [H,ho,flag_off R w tag orth,mul_zero]
  have Q:=single_val_mem R ψ (z • x) hp hφ
  rw [single_eval,hO,add_zero,amp_scaled,amp_scaled,map_mul,map_mul] at Q
  simp only [Complex.star_def,Complex.normSq_conj] at Q
  convert Q using 1;linear_combination -(Sq z)*h.1 - value (theta R)*hz
end
end NTag.Qutrit.Res.Coh
