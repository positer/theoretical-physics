import PhaseExample
namespace Nielsen.PhaseMain
open Nielsen.Triangle Nielsen.GaugePhysical
/-- Three independently chosen phase references; no relabelling and no conjugation. -/
def CanMakeReal (a b c:ℂ):Prop:=∃ x y w:ℂ, ‖x‖=1 ∧ ‖y‖=1 ∧ ‖w‖=1 ∧
 (star x*a*y).im=0 ∧ (star y*b*w).im=0 ∧ (star w*c*x).im=0
theorem realGauge_iff (a b c:ℂ) (hab:‖a‖=‖b‖) (hac:‖a‖=‖c‖):
 CanMakeReal a b c ↔ (a*b*c).im=0 := by
 constructor
 · rintro ⟨x,y,w,hx,hy,hw,i,j,k⟩
   rw [←oriented a b c x y w hx hy hw]
   simp only [Complex.mul_im,i,j,k,mul_zero,zero_mul,zero_add,add_zero]
 · intro H
   by_cases A:a=0
   · have B : b=0:=norm_eq_zero.mp (by simpa [A] using hab.symm)
     have C0 : c=0:=norm_eq_zero.mp (by simpa [A] using hac.symm)
     exact ⟨1,1,1,by simp,by simp,by simp,by simp[A],by simp[B],by simp[C0]⟩
   have AN:=norm_ne_zero_iff.mpr A
   have BN:‖b‖≠0:=hab ▸ AN
   have B:b≠0:=norm_ne_zero_iff.mp BN
   let y:ℂ:=(‖a‖:ℂ)/a
   let w:ℂ:=(‖a‖:ℂ)*(‖b‖:ℂ)/(a*b)
   have hy:‖y‖=1:=by simp [y,norm_div,AN]
   have hw:‖w‖=1:=by simp [w,norm_div,norm_mul,AN,BN]
   have ay:star (1:ℂ)*a*y=‖a‖:=by simp [y];field_simp
   have bw:b*w=y*‖b‖:=by dsimp[y,w];field_simp
   have bw':star y*b*w=‖b‖:=by rw [mul_assoc,bw,←mul_assoc,starunit hy,one_mul]
   have orbit:=oriented a b c (1:ℂ) y w (by simp) hy hw
   rw [ay,bw'] at orbit
   have im : ((((‖a‖:ℝ):ℂ)*(‖b‖:ℝ))*(star w*c*1)).im=0:=(congrArg Complex.im orbit).trans H
   simp [Complex.mul_im,Complex.mul_re,AN,BN] at im
   exact ⟨1,y,w,by simp,hy,hw,by rw [ay];rfl,by rw [bw'];rfl,by simpa using im⟩
end Nielsen.PhaseMain
