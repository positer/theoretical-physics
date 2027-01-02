import NTag.QutritDefect
namespace NTag.Qutrit.Res.Coh
noncomputable section
open scoped BigOperators ComplexConjugate
variable {K : Type*} [Fintype K]
theorem ov_cs (x y:K→ℂ):Sq (ov x y)≤en x*en y := by
  simpa [ov,mix] using weighted_cauchy (fun _:K=>1) x y (by simp [Sq])
theorem ov_rev (x y : K→ℂ) : ov y x = star (ov x y) := by
  simp only [ov,star_sum,star_mul',star_star]; apply Finset.sum_congr rfl;intros;ring
theorem ov_diff (u v x : K→ℂ) (b:ℂ) :
    ov (fun i=>u i-b*v i) x = ov u x-b*ov v x := by
  simp only [ov,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
theorem en_diff (u v : K→ℂ) (b:ℂ) :
 en (fun i=>u i-b*v i)=en u+Sq b*en v-2*(ov u v*star b).re := by
  have H (i:K):Sq (u i-b*v i)=Sq (u i)+Sq b*Sq (v i)-2*((u i*star (v i))*star b).re := by
    simp [Complex.normSq_sub,Complex.normSq_mul,Complex.star_def,Complex.mul_re,Complex.mul_im]; ring
  simp only [en,H,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    ov,Finset.sum_mul,Complex.re_sum]
theorem cs_res (u v x : K→ℂ) (b:ℂ) (t:ℝ) (ht:0<t) :
 Sq (ov u x) ≤ (en (fun i=>u i-b*v i)+t*Sq b)*(en x+Sq (ov v x)/t) := by
  let d := Real.sqrt t
  have hd : d^2=t := Real.sq_sqrt ht.le
  have hdn : d≠0 := (Real.sqrt_pos.mpr ht).ne'
  let a : Option K→ℂ := Option.elim' ((d:ℂ)*b) (fun i=>u i-b*v i)
  let y : Option K→ℂ := Option.elim' (star (ov v x)/(d:ℂ)) x
  have hA : en a = en (fun i=>u i-b*v i)+t*Sq b := by
    simp [en,a,Fintype.sum_option,map_mul,Complex.normSq_ofReal,←sq,hd,add_comm]
  have hY : en y = en x+Sq (ov v x)/t := by
    simp [en,y,Fintype.sum_option,map_div₀,Complex.star_def,Complex.normSq_ofReal,←sq,hd,add_comm]
  have hAY : ov a y = ov u x := by
    unfold ov;rw [Fintype.sum_option]
    change (d:ℂ)*b*star (star (ov v x)/(d:ℂ))+ov (fun i=>u i-b*v i) x=ov u x
    simp only [star_div₀,star_star,Complex.star_def,Complex.conj_ofReal,map_div₀,RingHomCompTriple.comp_apply,RingHom.id_apply]
    change (d:ℂ)*b*(ov v x/(d:ℂ))+ov (fun i=>u i-b*v i) x=_
    rw [ov_diff]; field_simp [hdn] <;> ring
  simpa only [hA,hY,hAY] using ov_cs a y
/-- For a unit target and unit diagonal channel branch the discarded jump branches
are negative. The exact maximum of the remaining two-vector form is the positive root. -/
theorem two_vec_upper (u v x : K→ℂ) (hu:en u=1) (hv:en v=1) (L:ℝ)
 (hL:0<L) (root: (1-L)*(1+3*L)≤ Sq (ov u v)) :
 Sq (ov u x) - Sq (ov v x)/3 ≤ L*en x := by
  let c := ov u v
  let d : ℝ := 1+3*L
  have hd : 0<d := by dsimp [d]; linarith
  let b := c/(d:ℂ)
  have hsq : Sq b=Sq c/d^2 := by simp [b,map_div₀,Sq,Complex.normSq_ofReal,pow_two]
  have hre : (c*star b).re=Sq c/d := by
    simp [b,Complex.star_def,←mul_div_assoc,Complex.mul_conj,Complex.div_ofReal_re]
  have h := cs_res u v x b (3*L) (by positivity)
  rw [en_diff,hu,hv,mul_one] at h
  change Sq (ov u x)≤(1+Sq b-2*(c*star b).re+3*L*Sq b)*_ at h
  rw [hsq,hre] at h
  have he : 1+Sq c/d^2-2*(Sq c/d)+3*L*(Sq c/d^2)=1-Sq c/d := by
    field_simp [hd.ne'];dsimp [d];ring
  rw [he] at h
  have hcut : 1-Sq c/d≤L := by have := (le_div_iff₀ hd).mpr root;linarith
  have ex : 0≤en x := Finset.sum_nonneg fun i _=>Complex.normSq_nonneg _
  have hb : 0≤ en x+Sq (ov v x)/(3*L) := add_nonneg ex (div_nonneg (Complex.normSq_nonneg _) (by positivity))
  have hg := h.trans (mul_le_mul_of_nonneg_right hcut hb)
  have hh : L*(en x+Sq (ov v x)/(3*L))=L*en x+Sq (ov v x)/3 := by field_simp <;> ring
  rw [hh] at hg;linarith
end
end NTag.Qutrit.Res.Coh
