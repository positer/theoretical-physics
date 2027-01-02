import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import NTag.NAnglePerfect
import NTag.NAngleGate
namespace NTag.Qutrit.Res.Coh
noncomputable section
open scoped BigOperators ComplexConjugate
theorem diag_density {r} (ψ:Matrix I3 (Fin r) ℂ) (H:∀ i j:I3,i≠j→xmat ψ ψ i j=0):
 xmat ψ ψ=Matrix.diagonal (fun i=>(pop ψ i:ℂ)) := by
  ext i j : 1
  by_cases h:i=j
  · subst j;simp [xmat_entry,pop,Complex.star_def,Complex.mul_conj]
  · simp [H i j h,h]
theorem three_positive (θ:ℝ) (hc:Real.cos θ<0) (hc':Real.cos θ≠ -1) (w:I3→ℝ)
 (hn:∀i,0≤w i) (hs:∑i,w i=1) (hz:moment θ w=0):∀i,0<w i := by
  have hsn:Real.sin θ ≠0:= by
    intro h;apply hc';have hi:=Real.sin_sq_add_cos_sq θ;rw [h] at hi
    rcases mul_eq_zero.mp (show (Real.cos θ-1)*(Real.cos θ+1)=0 by nlinarith) with hp |hm <;> linarith
  have hre:=congrArg Complex.re hz;have him:=congrArg Complex.im hz
  have im (t:ℝ):(cis t).im=Real.sin t := by simp [cis,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  simp [moment,Complex.mul_re,cis_re] at hre
  simp [moment,Complex.mul_im,im] at him
  have heq:w 0=w 2 := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show Real.sin θ*(w 0-w 2)=0 by linarith)).resolve_left hsn
  have H:w 0+w 1+w 2=1 := by simpa [Fin.sum_univ_three] using hs
  have p:0<w 0:=by by_contra! h;have h0:=le_antisymm h (hn 0);rw [h0,←heq,h0] at hre H;norm_num at hre H;linarith
  have y:0<w 1:=by nlinarith [mul_neg_of_neg_of_pos hc p]
  intro i
  fin_cases i
  · exact p
  · exact y
  · exact heq ▸ p
theorem no2 {R:ℝ} (hc:Real.cos (theta R)<0) (hne:Real.cos (theta R) ≠ -1):
 1∉TrueScores 2 1 R := by
  intro h;obtain ⟨ψ,hψ,hz,H⟩:=moment_zero_of_perfect R h
  have hp:=three_positive _ hc hne _ (pop_nonneg ψ) hψ hz
  have hd:(xmat ψ ψ).det = 0 := by simp only [Matrix.det_fin_three,xmat_entry,Fin.sum_univ_two];ring
  rw [diag_density ψ H,Matrix.det_diagonal] at hd
  exact (Finset.prod_ne_zero_iff.mpr (fun i _=>by exact_mod_cast (hp i).ne')) hd
theorem two_perfect_iff {R:ℝ} (hc:Real.cos (theta R)<0):
  1∈TrueScores 2 1 R ↔ Real.cos (theta R)= -1 :=
 ⟨fun h=> Classical.byContradiction fun n=>no2 hc n h,fun h=>(true_two_pi R h).1⟩
theorem two_perfect_phases {R:ℝ} (hc:Real.cos (theta R)<0):
  1∈TrueScores 2 1 R ↔ ∃ k:ℤ, Real.pi + k*(2*Real.pi)=theta R :=
 (two_perfect_iff hc).trans Real.cos_eq_neg_one_iff
theorem no1 (R:ℝ):1∉TrueScores 1 1 R := by
 intro h;obtain ⟨ψ,hψ,hz,H⟩:=moment_zero_of_perfect R h
 obtain ⟨i,hi⟩:∃i,0<pop ψ i:=by
   by_contra! hn
   have h:=Finset.sum_nonpos (s:=Finset.univ) (fun i _=>hn i)
   change frob ψ≤0 at h;linarith
 have hne:ψ i 0≠0:=by intro e;simp [pop,e] at hi
 have hzero (j:I3) (hji:j≠i):pop ψ j=0:=by
   have hh:=H j i hji;simp only [xmat_entry,Fin.sum_univ_one] at hh
   have e:= (mul_eq_zero.mp hh).resolve_right (fun n=>hne (star_eq_zero.mp n))
   simp [pop,e]
 have hone:pop ψ i=1 := by
   have hh:∑j,pop ψ j=1:=hψ
   rwa [Finset.sum_eq_single i (fun j _ ne=>hzero j ne) (by simp)] at hh
 have hm : (∑ j,(![cis (theta R),1,cis (-theta R)]:I3→ℂ) j*(pop ψ j:ℂ))=0 := by
   simpa [moment,Fin.sum_univ_three] using hz
 rw [Finset.sum_eq_single i (fun j _ ne=>by simp [hzero j ne]) (by simp),hone,Complex.ofReal_one,mul_one] at hm
 fin_cases i <;> simp [cis,Complex.exp_ne_zero] at hm
end
end NTag.Qutrit.Res.Coh
