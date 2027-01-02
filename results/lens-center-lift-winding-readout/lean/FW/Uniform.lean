import FW.Resource
set_option autoImplicit false
noncomputable section
open Complex
namespace FW
variable {S O : Type*} [Fintype S] [Fintype O]
theorem energy_plus (a b:S→ℂ) (v:ℂ) (h:‖v‖=1) :
    energy (a+v • b)=energy a+energy b+2*(v*ip a b).re := by
  have H:=residual a b (-v)
  rw [neg_smul,sub_neg_eq_add,←Complex.sq_norm,norm_neg,h,one_pow,one_mul,neg_mul,neg_re] at H; linarith
theorem born_phase (D:Detector S O) (a b:S→ℂ) (v:ℂ) (h:‖v‖=1) :
    prob D a (v • b) = energy (D.A a)+energy (D.B b)+2*(v*ip (D.A a) (D.B b)).re := by
  unfold prob; rw [map_smul]; exact energy_plus _ _ _ h
def u (k:ℕ):ℂ := W 5 k 0
def delta (k:ℕ) : ℂ := ((3*u k+2)/5) * (1-z^k)
def uniformRead (D:Detector S O) (a b:S→ℂ) (w k:ℕ) :=
    (∑ i:Fin 5,prob D a ((W w k i) • b))/5
theorem averaged (D:Detector S O) (a b:S→ℂ) (w k:ℕ) :
    uniformRead D a b w k=(3*prob D a ((W w k 0) • b)+2*prob D a ((W w k 3) • b))/5 := by
  unfold uniformRead; simp [Fin.sum_univ_succ,W,eig]; ring
theorem delta_read (D:Detector S O) (a b:S→ℂ) (k:ℕ) :
    uniformRead D a b 5 k-uniformRead D a b 8 k=2*(delta k*ip (D.A a) (D.B b)).re := by
  have oneD:W 5 k 3=1 := by simp [W,eig,show ζ^60=1 by rw [root_reduce]; norm_num]
  rw [averaged,averaged,born_phase D a b _ (W_unit 5 k 0),born_phase D a b _ (W_unit 5 k 3),
        born_phase D a b _ (W_unit 8 k 0),born_phase D a b _ (W_unit 8 k 3)]
  simp only [central_winding,oneD,delta,u]
  simp [mul_re,mul_im]; ring
theorem uniform_identity (D:Detector S O) (a b:S→ℂ) (k:ℕ) (e:ℂ) (d:ℝ) (hh:(d:ℂ)*e=delta k) (he:‖e‖=1) :
    uniformRead D a b 5 k-uniformRead D a b 8 k =
       d/2*(prob D a (e • b)-prob D a ((-e) • b)) := by
  rw [delta_read,←hh,born_phase _ _ _ _ he, born_phase _ _ _ _ (by rwa [norm_neg])]
  simp [mul_re,mul_im]; ring
theorem uniform_upper (D:Detector S O) (a b:S→ℂ) (hn:energy a+energy b=1) (k:ℕ) :
    uniformRead D a b 5 k - uniformRead D a b 8 k ≤ ‖delta k‖/2 := by
  by_cases hz : delta k=0
  · simp [delta_read,hz]
  · let d:=‖delta k‖
    have hd : 0<d := norm_pos_iff.mpr hz
    let e:=delta k/(d:ℂ)
    have he:‖e‖=1 := by simp [e,d,hz]
    have hh:(d:ℂ)*e=delta k := by dsimp [e]; field_simp [show (d:ℂ)≠0 by exact_mod_cast hd.ne']
    rw [uniform_identity _ _ _ _ _ _ hh he]
    have h := D.contract a (e • b); rw [energy_arm _ _ he,hn] at h
    have h0 := prob_nonneg D a ((-e) • b)
    change prob _ _ _≤1 at h; change _≤d/2
    nlinarith [mul_nonneg hd.le (sub_nonneg.mpr h),mul_nonneg hd.le h0]
theorem uniform_attained [DecidableEq S] (j:S) (k:ℕ) : ∃ (D:Detector S Unit) (a b:S→ℂ),
    energy a+energy b=1 ∧ uniformRead D a b 5 k -uniformRead D a b 8 k=‖delta k‖/2 := by
  by_cases hz:delta k=0
  · exact ⟨opt j 1 (by simp),basis j,basis j,basis_normalization j,by simp [delta_read,hz]⟩
  · let d:=‖delta k‖; have hd:0<d:=norm_pos_iff.mpr hz
    let e:=delta k/(d:ℂ); have he:‖e‖=1 := by simp [e,d,hz]
    have hh:(d:ℂ)*e=delta k := by dsimp [e]; field_simp [show (d:ℂ)≠0 by exact_mod_cast hd.ne']
    refine ⟨opt j e he,basis j,basis j,basis_normalization j,?_⟩
    rw [uniform_identity _ _ _ _ _ _ hh he,(opt_balanced j e he).1,(opt_balanced j e he).2]; change _=d/2; ring
theorem trace_formula (k:ℕ): ‖delta k‖/2=(‖3*u k+2‖/5)*|Real.sin (2*Real.pi*k/5)| := by
  rw [←z_chord,delta,norm_mul,norm_div]; norm_num; ring
end FW
