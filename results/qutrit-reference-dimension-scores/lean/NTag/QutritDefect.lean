import NTag.Qutrit
namespace NTag.Qutrit
noncomputable section
open scoped BigOperators ComplexConjugate
variable {K : Type*} [Fintype K]
def en (x : K → ℂ) : ℝ := ∑ i, Sq (x i)
def mix (w x y : K → ℂ) : ℂ := ∑ i, w i * x i * star (y i)
def ov (x y : K → ℂ) : ℂ := ∑ i, x i * star (y i)
theorem weighted_cauchy (w x y : K → ℂ) (hw : ∀ i, Sq (w i)=1) :
    Sq (mix w x y) ≤ en x * en y := by
  have hw' (i:K) : ‖w i‖=1 := by
    have h:=hw i; rw [Complex.normSq_eq_norm_sq] at h; nlinarith [norm_nonneg (w i)]
  have h := norm_sum_le (Finset.univ : Finset K) (fun i=>w i*x i*star (y i))
  simp only [norm_mul,hw',one_mul,norm_star] at h
  have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset K) (fun i=>‖x i‖) (fun i=>‖y i‖)
  rw [Complex.normSq_eq_norm_sq]
  simpa only [mix,en,Sq,Complex.normSq_eq_norm_sq] using
    (le_trans (pow_le_pow_left₀ (norm_nonneg _) h 2) hh)
theorem residual_energy (x y : K → ℂ) (t:ℝ) (ht : ov x y = (t:ℂ))
    (hx:en x=1) (hy:en y=1) :
    en (fun i=> y i-(t:ℂ)*x i) = 1-t^2 := by
  have h1 : ∀ i,Sq (y i-(t:ℂ)*x i)=Sq (y i)-2*t*(x i*star (y i)).re+t^2*Sq (x i) := by
    intro i; simp [Complex.normSq_apply,Complex.star_def,Complex.mul_re,Complex.mul_im]; ring
  have h2 := congrArg Complex.re ht
  simp only [ov,Complex.re_sum, Complex.ofReal_re] at h2
  simp only [en,h1,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  change en y - 2*t*_+t^2*en x=_
  rw [hx,hy,h2]; ring
theorem split_residue (w x y : K → ℂ) (t:ℝ) :
    mix w x y-star (mix (fun i=>star (w i)) x y) =
     mix w x (fun i=>y i-(t:ℂ)*x i) - mix w (fun i=>y i-(t:ℂ)*x i) x := by
  simp only [mix,Complex.star_def,map_sum,map_mul,map_sub,Complex.conj_ofReal,
    RingHomCompTriple.comp_apply,RingHom.id_apply,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  ring
theorem squared_defect (w x y : K → ℂ) (t:ℝ) (ht : ov x y=(t:ℂ))
    (hx:en x=1) (hy:en y=1) (hw:∀ i,Sq (w i)=1) :
    Sq (mix w x y) - 2*Sq (mix (fun i=>star (w i)) x y) ≤ 8*(1-t^2) := by
  let d:=fun i => y i-(t:ℂ)*x i
  have hd : en d=1-t^2 := residual_energy x y t ht hx hy
  have h1:=weighted_cauchy w x d hw
  have h2:=weighted_cauchy w d x hw
  rw [hd,hx,one_mul] at h1
  rw [hd,hx,mul_one] at h2
  have h3 := norm_sub_le (mix w x d) (mix w d x)
  have h4 := split_residue w x y t
  change _ = mix w x d - mix w d x at h4
  rw [←h4] at h3
  let v:=mix w x y
  let u:=mix (fun i=>star (w i)) x y
  have hh : ‖v‖ ≤ ‖v-star u‖+‖u‖ := by simpa using norm_add_le (v-star u) (star u)
  simp only [Sq,Complex.normSq_eq_norm_sq] at h1 h2 ⊢
  change ‖v‖^2-2*‖u‖^2≤_
  have h5 : ‖v‖ ≤ ‖mix w x d‖+‖mix w d x‖+‖u‖ := hh.trans (add_le_add_left h3 _)
  have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
  nlinarith [sq_nonneg (‖mix w x d‖-‖mix w d x‖),sq_nonneg (‖u‖-(‖mix w x d‖+‖mix w d x‖))]
end
end NTag.Qutrit
