import FW.Optimal
import FW.Fibers
import Mathlib.Analysis.InnerProductSpace.PiL2
set_option autoImplicit false
noncomputable section
open Complex
namespace FW
variable {S : Type*} [Fintype S]
def ip (x y:S→ℂ) : ℂ := ∑ i,star (x i)*y i
theorem ip_realization (x y:S→ℂ) : inner ℂ (WithLp.toLp 2 x : EuclideanSpace ℂ S) (WithLp.toLp 2 y : EuclideanSpace ℂ S)=ip x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct,ip,mul_comm]
theorem ip_cauchy (x y:S→ℂ) : normSq (ip x y) ≤ energy x * energy y := by
  let X : EuclideanSpace ℂ S := WithLp.toLp 2 x
  let Y : EuclideanSpace ℂ S := WithLp.toLp 2 y
  have h := norm_inner_le_norm (𝕜:=ℂ) X Y
  have h' := mul_self_le_mul_self (norm_nonneg _) h
  rw [ip_realization x y] at h' 
  have ex : ‖X‖^2=energy x := by rw [EuclideanSpace.norm_sq_eq]; simp [X,energy,Complex.sq_norm]
  have ey : ‖Y‖^2=energy y := by rw [EuclideanSpace.norm_sq_eq]; simp [Y,energy,Complex.sq_norm]
  rw [← pow_two, ←pow_two,mul_pow,Complex.sq_norm,ex,ey] at h'; exact h'
theorem ip_self (x:S→ℂ) : ip x x=(energy x:ℂ) := by
  unfold ip energy; push_cast; apply Finset.sum_congr rfl
  intro i _; exact Complex.normSq_eq_conj_mul_self.symm
def project (x:S→ℂ) (y:S→ℂ) : ℝ := normSq (ip x y)
theorem project_probability (x y:S→ℂ) (hx : energy x=1) : 0≤project x y ∧ project x y≤energy y := by
  exact ⟨normSq_nonneg _,by simpa [project,hx] using ip_cauchy x y⟩
theorem project_certain (x y:S→ℂ) (hx:energy x=1) (hy:ip x y=0) :
    project x x-project x y=1 := by simp [project,ip_self,hx,hy]
/-- Path amplitudes, one color eigen-coordinate, winding independently specified per arm. -/
def path (x:S→ℂ) (wind:S→ℕ) (w:ℕ) (i:Fin 5) := fun s=>W w (wind s) i*x s
theorem path_energy (x:S→ℂ) (wind:S→ℕ) (w:ℕ) (i:Fin 5) : energy (path x wind w i)=energy x := by
  simp [energy,path,normSq_mul,←Complex.sq_norm (W _ _ _),W_unit]
theorem pair_overlap (x:S→ℂ) (wind:S→ℕ) (i:Fin 5) :
  ip (path x wind 5 i) (path x wind 8 i)=∑ s, (normSq (x s):ℂ)*z^(wind s) := by
  unfold ip path; apply Finset.sum_congr rfl; intro s hs
  rw [central_winding, star_mul, Complex.normSq_eq_conj_mul_self]
  have h := conj_eq_inv _ (W_unit 5 (wind s) i); change _*_ =1 at h
  calc _ = (W 5 (wind s) i*star (W 5 (wind s) i))*(star (x s)*x s*z^wind s) := by ring
       _ = _ := by rw [h,one_mul]; rfl
def p : ℝ := (5-Real.sqrt 5)/10
def q : ℝ := Real.sqrt 5 / 5
theorem p_pos : 0≤p := by unfold p; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
theorem q_pos : 0≤q := by unfold q; positivity
theorem prob_total : p+q+p=1 := by unfold p q; ring
theorem phase_re (a:ℕ) : (ζ^a).re=Real.cos (2*Real.pi*a/15) := by
  unfold ζ; rw [←Complex.exp_nat_mul,show (a:ℂ)*(2*(Real.pi:ℂ)*I/15)=((2*Real.pi*a/15:ℝ):ℂ)*I by push_cast; ring,
    Complex.exp_mul_I,Complex.add_re, Complex.mul_I_re,Complex.cos_ofReal_re,Complex.sin_ofReal_im]; ring
theorem z_re : z.re= -(1+Real.sqrt 5)/4 := by
  rw [z,phase_re]; norm_num only [Nat.cast_ofNat]; rw [show 2*Real.pi*(6:ℝ)/15=Real.pi-Real.pi/5 by ring,Real.cos_pi_sub,Real.cos_pi_div_five]; ring
theorem unit_poly (v:ℂ) (hu:‖v‖=1) : 1-(2*(v.re:ℂ))*v+v^2=0 := by
  have h := conj_eq_inv v hu
  have hs : v+star v=2*(v.re:ℂ) := by apply Complex.ext <;> simp; ring
  rw [←hs]; linear_combination -h
theorem three_cancel : (p:ℂ)+(q:ℂ)*z+(p:ℂ)*z^2=0 := by
  have h : q = -(2*z.re)*p := by rw [z_re]; unfold q p; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
  rw [h]; push_cast; linear_combination (p:ℂ) * unit_poly z z_unit
def triple : Fin 3→ℂ := ![(Real.sqrt p:ℂ),(Real.sqrt q:ℂ),(Real.sqrt p:ℂ)]
theorem root_prob (v:ℝ) (h:0≤v) : normSq (Real.sqrt v : ℂ)=v := by simp [normSq_apply, ←pow_two,Real.sq_sqrt h]
theorem triple_norm : energy triple=1 := by simpa [energy,Fin.sum_univ_succ,triple,root_prob _ p_pos,root_prob _ q_pos,add_assoc] using prob_total
theorem triple_perfect (i:Fin 5) : project (path triple Fin.val 5 i) (path triple Fin.val 5 i)-
    project (path triple Fin.val 5 i) (path triple Fin.val 8 i)=1 := by
  apply project_certain
  · rw [path_energy,triple_norm]
  · rw [pair_overlap]; simpa [Fin.sum_univ_succ,triple,root_prob _ p_pos,root_prob _ q_pos,add_assoc] using three_cancel
end FW
