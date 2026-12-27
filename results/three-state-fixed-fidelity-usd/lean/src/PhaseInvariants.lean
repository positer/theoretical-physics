import PhaseGauge
namespace Nielsen.PhaseMain
open Nielsen.PhaseOrder Nielsen.PhaseSpectrum Nielsen.Cyclic Nielsen.Triangle Matrix
open scoped Matrix ComplexOrder
variable {α:Type*} [Fintype α] [DecidableEq α]
theorem gaugeChar (T:Matrix α L ℂ) (u:L→ℂ) (hu:∀ i,‖u i‖=1) (s:ℂ) :
 ((rephase T u)ᴴ*rephase T u - s • (1:Matrix L L ℂ)).det =
 (Tᴴ*T - s • (1:Matrix L L ℂ)).det := by
 let d:=diagonal u
 have orig:rephase T u=T*d:=by ext i j;simp [d,rephase,Matrix.mul_diagonal,mul_comm]
 have unit:dᴴ*d=1 := by
   ext i j;by_cases h:i=j
   · subst j;simp [d,Matrix.mul_diagonal,Matrix.one_apply,Matrix.conjTranspose_apply];exact starunit (hu i)
   · simp [d,Matrix.mul_diagonal,Matrix.one_apply,Matrix.conjTranspose_apply,h,Ne.symm h]
 have dst:dᴴ.det*d.det=1:=by rw [←Matrix.det_mul,unit,Matrix.det_one]
 have rel:(rephase T u)ᴴ*rephase T u - s • (1:Matrix L L ℂ) =
     dᴴ*(Tᴴ*T-s • (1:Matrix L L ℂ))*d := by
   rw [orig,Matrix.conjTranspose_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,unit]
   simp only [Matrix.mul_assoc]
 rw [rel,Matrix.det_mul,Matrix.det_mul]
 calc _ = (dᴴ.det*d.det)*(Tᴴ*T-s • (1:Matrix L L ℂ)).det := by ring
      _ = _ := by rw [dst,one_mul]
theorem determinantLoop (z:ℂ):
 (Matrix.of (g z (star z)):Matrix L L ℂ).det = ((1-3*Complex.normSq z+2*(z^3).re:ℝ):ℂ) := by
 rw [Matrix.det_fin_three]
 simp [g,next,Matrix.cons_val]
 apply Complex.ext <;>
   simp [pow_succ,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.normSq_apply] <;> ring
theorem strictlyMore {r:ℝ} (hr:0<r) (p:Pt r) (ha:0<p.a):p.P₂<p.D := by
 have h0:=mul_pos ha (ha.trans_le p.ab)
 have hc:1<p.c:=by linarith [(p.bounds hr.le).2.2.1]
 have lo:p.P₂≤p.a*p.b:=min_le_left _ _
 exact lo.trans_lt (by unfold Pt.D;simpa using mul_lt_mul_of_pos_left hc h0)
theorem troughValues {r:ℝ} {p:Pt r} (h:p.c=3/2) (hR:1/5≤r) (ha:0<p.a):
 p.D=9/8*(1-4*r^2) ∧ p.P₂=3*(1-r^2)-9/4 := by
 rw [←p.identities.2.1,largeSector hR p ha,h];unfold q A;constructor <;> ring
end Nielsen.PhaseMain
