import FW.Base
set_option autoImplicit false
noncomputable section
namespace FW
open Complex
section
variable {ι ο : Type*} [Fintype ι] [Fintype ο]
def energy {α : Type*} [Fintype α] (v : α → ℂ) : ℝ := ∑ i, Complex.normSq (v i)
theorem energy_nn {α : Type*} [Fintype α] (v : α → ℂ) : 0 ≤ energy v := Finset.sum_nonneg (fun _ _=>Complex.normSq_nonneg _)
def arm (v : ι → ℂ) (b : ℂ) : ι → ℂ := b • v
theorem energy_arm (v : ι → ℂ) (b : ℂ) (h : ‖b‖ = 1) : energy (b • v) = energy v := by
  simp [energy, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, ← Complex.sq_norm b, h]
/-- Common outcome Kraus map on the two arms; outputs may include a Kraus/environment index. -/
structure Detector (ι ο : Type*) [Fintype ι] [Fintype ο] where
  A : (ι → ℂ) →ₗ[ℂ] (ο → ℂ)
  B : (ι → ℂ) →ₗ[ℂ] (ο → ℂ)
  contract : ∀ a b, energy (A a + B b) ≤ energy a + energy b
def prob (D : Detector ι ο) (a b : ι → ℂ) := energy (D.A a + D.B b)
theorem prob_nonneg (D : Detector ι ο) (a b : ι → ℂ) : 0 ≤ prob D a b := energy_nn _
/-- Pointwise polarization in the chord direction: no trace-distance or optimal-detector axiom. -/
theorem chord_polar (a b t e : ℂ) (d : ℝ) (ht : normSq t = 1)
    (h : (d:ℂ)*e = 1-t) :
    normSq (a+b) - normSq (a+t*b) =
      d/2 * (normSq (a+e*b) - normSq (a+(-e)*b)) := by
  have hr := congrArg re h; have hi := congrArg im h
  simp [mul_re,mul_im] at hr hi
  simp only [normSq_apply] at ht
  simp only [normSq_apply,add_re,add_im,mul_re,mul_im,neg_re,neg_im]
  linear_combination (b.re*b.re + b.im*b.im) * -ht + (-2*a.re*b.re -2*a.im*b.im)*hr + (2*a.re*b.im -2*a.im*b.re)*hi
theorem prob_chord (D : Detector ι ο) (a b : ι → ℂ) (t e : ℂ) (d : ℝ)
    (ht : normSq t = 1) (h : (d:ℂ)*e = 1-t) :
    prob D a b - prob D a (t • b) =
       d/2 * (prob D a (e • b) - prob D a ((-e) • b)) := by
  simp only [prob,energy,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => chord_polar _ _ _ _ _ ht h)
theorem sharp_signed_upper (D : Detector ι ο) (a b : ι → ℂ) (t : ℂ)
    (ht : ‖t‖=1) (hn : energy a+energy b=1) :
    prob D a b - prob D a (t • b) ≤ ‖1-t‖/2 := by
  by_cases hzero : 1-t=0
  · have h1 : t=1 := by linear_combination -hzero
    simp [h1]
  · let d := ‖1-t‖
    let e := (1-t)/(d:ℂ)
    have hd : 0<d := norm_pos_iff.mpr hzero
    have heq : (d:ℂ)*e=1-t := by dsimp [e]; field_simp [show (d:ℂ)≠0 by exact_mod_cast hd.ne']
    have he : ‖e‖=1 := by simp [e,d,hzero]
    have ht' : normSq t = 1 := by rw [← Complex.sq_norm,ht]; norm_num
    rw [prob_chord _ _ _ _ _ _ ht' heq]
    have hp := D.contract a (e • b); rw [energy_arm _ _ he,hn] at hp
    have hm := prob_nonneg D a ((-e) • b)
    change prob D a (e • b) ≤ 1 at hp
    change _ ≤ d/2
    nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hp),mul_nonneg hd.le hm]
/-- The quantum model explicitly includes the winding holonomy on each fundamental coordinate,
    tensored with the identity on any finite reference. -/
def loop {R : Type*} (w k : ℕ) (b : Fin 5 × R → ℂ) : Fin 5 × R → ℂ :=
 fun j => W w k j.1*b j
theorem loop_energy {R : Type*} [Fintype R] (w k : ℕ) (b : Fin 5 × R → ℂ) :
    energy (loop w k b)=energy b := by
  simp [energy,loop,normSq_mul,← Complex.sq_norm (W _ _ _),W_unit]
theorem loop8 {R : Type*} (k : ℕ) (b : Fin 5 × R → ℂ) :
    loop 8 k b=(z^k) • loop 5 k b := by
  ext j; simp [loop,central_winding,mul_assoc]
theorem physical_upper {R : Type*} [Fintype R] (D : Detector (Fin 5 × R) ο)
    (k : ℕ) (a b : Fin 5 × R → ℂ) (h : energy a+energy b=1) :
    prob D a (loop 5 k b) - prob D a (loop 8 k b) ≤ |Real.sin (2*Real.pi*k/5)| := by
  rw [loop8,←z_chord]
  exact sharp_signed_upper _ _ _ _ (by simp [norm_pow,z_unit]) (by rwa [loop_energy])
end
end FW
