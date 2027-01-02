import NTag.NResSpectrum
import NTag.NResPhysical
namespace NTag.Qutrit.Res
noncomputable section
open scoped ComplexConjugate Matrix BigOperators ComplexOrder
def form (t:ℝ) (d:I3→ℂ):ℝ := (2/3+t)*Sq (∑ i,d i)-t*Sq (∑ i,diagPhase i*d i)+(∑ i,Sq (d i))/3
theorem form_score {t} (X:Matrix I3 I3 ℂ): tauScore t X=form t (fun i=>X i i)-frob X/3 := by
  unfold tauScore form tr0 pos
  linarith [decomposed X]
theorem form_sq (t:ℝ) (v w:I3→ℂ) :
 (form t (fun i=>v i*star (w i)):ℂ) = star w ⬝ᵥ ((normal t v) *ᵥ w) := by
  simp only [form,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,
    Sq,←Complex.mul_conj,Complex.ofReal_sum,map_sum,map_mul,Complex.star_def,RingHomCompTriple.comp_apply,RingHom.id_apply,
    dotProduct,Matrix.mulVec,Pi.star_apply,normal,cc_entry]
  norm_num [Fin.sum_univ_three]
  ring
theorem form_cap_normal {t:ℝ} (ht:0≤t) (v w:I3→ℂ) (hs:en v=1) :
    form t (fun i=>v i*star (w i))≤spec t*en w := by
  have P:= (cap_psd ht v (by simpa [en,Fin.sum_univ_three] using hs)).re_dotProduct_nonneg w
  have E:star w ⬝ᵥ w=(en w:ℂ) := by
    simp only [dotProduct,Pi.star_apply,en,Complex.ofReal_sum]
    apply Finset.sum_congr rfl;intro i _
    rw [mul_comm,Complex.star_def,Complex.mul_conj]
  simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,dotProduct_smul,
    E,←form_sq,smul_eq_mul,←Complex.ofReal_mul,←Complex.ofReal_sub] at P
  simpa using P
theorem form_scale (t:ℝ) (d:I3→ℂ) (k:ℂ) :
  form t (fun i=>k*d i)=Sq k*form t d := by
  have h (i:I3):diagPhase i * (k * d i)=k*(diagPhase i*d i):=by ring
  simp only [form,h,←Finset.mul_sum,map_mul]
  ring
theorem form_cap {t:ℝ} (ht:0≤t) (d:I3→ℂ) :
 form t d ≤ spec t*(∑ i,‖d i‖)^2 := by
  let m:=∑ i,‖d i‖
  have hm:0≤m:=Finset.sum_nonneg fun i _=>norm_nonneg _
  by_cases h0:m=0
  · have hd:∀ i,d i=0:=fun i=>norm_eq_zero.mp (le_antisymm ((Finset.single_le_sum (fun j (_:j∈Finset.univ)=>norm_nonneg (d j)) (Finset.mem_univ i)).trans h0.le) (norm_nonneg _))
    simp [hd,form,Sq]
  choose u hu he using fun i:I3=>has_phase (d i)
  let v:I3→ℂ:=fun i=>↑(Real.sqrt (‖d i‖/m))
  let w:I3→ℂ:=fun i=>v i * u i
  have hv (i):Sq (v i)=‖d i‖/m:=by simp only [v,Sq,Complex.normSq_ofReal,←sq,Real.sq_sqrt (div_nonneg (norm_nonneg _) hm)]
  have hV:en v=1:=by simp only [en,hv,←Finset.sum_div]; exact div_self h0
  have hW:en w=1:=by simpa [w,en,map_mul,hu] using hV
  have hd (i):v i * star (w i)=((1/m:ℝ):ℂ)*d i:=by
    have hU:u i*star (u i)=1:=by rw [Complex.star_def,Complex.mul_conj,hu];norm_num
    have h1:v i*star (v i)=((‖d i‖/m:ℝ):ℂ):=by rw [Complex.star_def,Complex.mul_conj,hv]
    calc _=(v i*star (v i))*star (u i):=by simp only [w,star_mul'];ring
         _=_ :=by rw [h1,Complex.ofReal_div,←he,Complex.ofReal_div,Complex.ofReal_one]; field_simp; linear_combination (d i)*(hU)
  have h:=form_cap_normal ht v w hV
  simp only [hd,form_scale,hW,mul_one,Sq,Complex.normSq_ofReal,one_div,←sq,inv_pow] at h
  calc _=(m^2)⁻¹*form t d*m^2:=by field_simp
       _≤spec t*m^2:=mul_le_mul_of_nonneg_right h (sq_nonneg m)
end
end NTag.Qutrit.Res
