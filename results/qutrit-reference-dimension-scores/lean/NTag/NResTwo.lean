import NTag.NResQuad
namespace NTag.Qutrit.Res
noncomputable section
open scoped ComplexConjugate Matrix BigOperators
theorem form_kernel (t:ℝ) (d:I3→ℂ): (form t d:ℂ)=∑ i,∑ j,d i*star (d j)*cc t i j := by
  simp only [form,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,
    Sq,←Complex.mul_conj,Complex.star_def,
    cc_entry,Fin.sum_univ_three,Fin.isValue,Fin.reduceEq,ite_false]
  norm_num [map_add,map_mul];ring
theorem cc_abs {t:ℝ} (ht:0≤t) (i j:I3): ‖cc t i j‖=if i=j then 1 else c t := by
  have h:‖a t‖=c t:=by
    have h':‖a t‖^2=c t^2:=by rw [←Complex.normSq_eq_norm_sq,csq ht,norm_a]
    calc ‖a t‖ = Real.sqrt (‖a t‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
         _ = c t := by rw [h',Real.sqrt_sq (show 0≤c t from Real.sqrt_nonneg _)]
  fin_cases i <;> fin_cases j <;> simp [cc,h]
theorem form_box {t:ℝ} (ht:0≤t) (d:I3→ℂ) :
    form t d ≤ c t*(∑ i,‖d i‖)^2+(1-c t)*(∑ i,Sq (d i)) := by
  have E:=congrArg Complex.re (form_kernel t d)
  simp only [Complex.ofReal_re,Complex.re_sum] at E
  rw [E]
  calc _ ≤ ∑ i,∑ j,‖d i‖*‖d j‖*(if i=j then 1 else c t) :=
        Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>by
          simpa [norm_mul,Complex.star_def,cc_abs ht] using Complex.re_le_norm (d i * star (d j) * cc t i j)
       _ = _ :=by simp [Fin.sum_univ_three,Sq,Complex.normSq_eq_norm_sq];ring
def val1 (t:ℝ):=spec t-1/3
def val2 (t:ℝ):=max (1/3+c t/2) (11/18+t)
theorem val1_nonneg (t):0≤val1 t:=by have h:1≤spec t:=le_max_left ..; unfold val1; linarith
theorem val2_nonneg {t} (ht:0≤t):0≤val2 t:=(show 0≤11/18+t by linarith).trans (le_max_right ..)
theorem one_pure_upper {t:ℝ} (ht:0≤t) (ψ φ:Matrix I3 (Fin 1) ℂ) (hψ:frob ψ=1) (hφ:frob φ=1):
 tauScore t (xmat ψ φ)≤val1 t := by
  let X:=xmat ψ φ
  have hF:frob X=1:=by dsimp [X]; rw [frob_one,hψ,hφ,one_mul]
  have hM:mass X≤1:=(mass_bounds ψ φ hψ hφ).1
  have hM0:0≤mass X:=by unfold mass;positivity
  have A:=form_cap ht (fun i=>X i i)
  change _≤spec t*mass X^2 at A
  have hS:0≤spec t:=(show (0:ℝ)≤1 by norm_num).trans (le_max_left ..)
  rw [form_score]; change _-frob X/3≤_; rw [hF]
  unfold val1; nlinarith [mul_nonneg hS (show 0≤1-mass X^2 by nlinarith [mul_nonneg (sub_nonneg.mpr hM) (show 0≤1+mass X by linarith)])]
theorem two_pure_upper {t:ℝ} (ht:0≤t) (ψ φ:Matrix I3 (Fin 2) ℂ) (hψ:frob ψ=1) (hφ:frob φ=1):
 tauScore t (xmat ψ φ)≤val2 t := by
  let X:=xmat ψ φ
  obtain ⟨hM,hF⟩:=mass_bounds ψ φ hψ hφ
  specialize hF rfl
  change mass X≤1 at hM
  change mass X^2≤2*frob X at hF
  have h0:0≤mass X:=by unfold mass;positivity
  have h1:mass X^2≤1:=by nlinarith [mul_nonneg (sub_nonneg.mpr hM) (show 0≤1+mass X by linarith)]
  have hc:2/3≤c t:=by
    have hh:=csq ht;unfold sqc at hh
    have H:0≤c t:=Real.sqrt_nonneg _
    by_contra! k
    nlinarith [mul_pos (sub_pos.mpr k) (show 0<2/3+c t by linarith),sq_nonneg t]
  have hD:∑ i,Sq (X i i)≤frob X:=by
    apply Finset.sum_le_sum;intro i _
    exact Finset.single_le_sum (fun j (_:j∈Finset.univ)=>Complex.normSq_nonneg (X i j)) (Finset.mem_univ i)
  change tauScore t X≤_
  rw [form_score]
  by_cases h:c t≤1
  · have B:=form_box ht (fun i=>X i i)
    change _≤c t*mass X^2+_ at B
    apply le_trans _ (le_max_left ..)
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hD),
      mul_nonneg (sub_nonneg.mpr hc) (show 0≤2*frob X-mass X^2 by linarith),
      mul_nonneg (show 0≤1/3+c t/2 by linarith) (sub_nonneg.mpr h1)]
  · have B:=form_cap ht (fun i=>X i i)
    change _≤spec t*mass X^2 at B
    have V:spec t-1/6≤val2 t:=by
      unfold spec val2; rw [max_eq_right (by apply le_trans _ (le_max_left ..);linarith)]
      rcases le_total ((1+c t)/2) (7/9+t) with hh|hh
      · rw [max_eq_right hh];linarith [le_max_right (1/3+c t/2) (11/18+t)]
      · rw [max_eq_left hh];linarith [le_max_left (1/3+c t/2) (11/18+t)]
    have hS:1≤spec t:=le_max_left ..
    nlinarith [mul_nonneg (show 0≤spec t-1/6 by linarith) (sub_nonneg.mpr h1)]
end
end NTag.Qutrit.Res
