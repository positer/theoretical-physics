import Triangle
namespace Nielsen.GaugePhysical
open Matrix Finset Nielsen.Cyclic Nielsen.CyclicOperational Nielsen.Triangle Nielsen.Discriminate
open scoped Matrix ComplexOrder
set_option maxHeartbeats 900000
variable {α:Type*} [Fintype α] [DecidableEq α]
/-- Any unit-norm three-state parent with equal edge magnitudes can be rephased to the
canonical cyclic model, without changing the physical probabilities of either readout. -/
theorem canonical (T:Matrix α L ℂ) (hn:∀ i,(Tᴴ*T) i i=1)
    (hb:‖(Tᴴ*T) 1 2‖=‖(Tᴴ*T) 0 1‖) (hc:‖(Tᴴ*T) 2 0‖=‖(Tᴴ*T) 0 1‖) :
    ∃ (z:ℂ) (u:L→ℂ), z^3=(Tᴴ*T) 0 1*(Tᴴ*T) 1 2*(Tᴴ*T) 2 0 ∧
     (∀ i,‖u i‖=1) ∧ (rephase T u)ᴴ*rephase T u=Matrix.of (g z (star z)) := by
  obtain ⟨z,u,v,hz,_,hu,hv,ha,hb,hc⟩:=gauge ((Tᴴ*T) 0 1) ((Tᴴ*T) 1 2) ((Tᴴ*T) 2 0) hb hc
  let w:L→ℂ:=![1,u,v]
  have hw(i:L):‖w i‖=1 := by fin_cases i <;> simp [w,hu,hv,Matrix.cons_val]
  let A:=(rephase T w)ᴴ*rephase T w
  have h0(i:L): A i i=1 := by
    change ((rephase T w)ᴴ*rephase T w) i i=1
    rw [gram_gauge,hn,mul_one,starunit (hw i)]
  have f01 : A 0 1=z := by
    change ((rephase T w)ᴴ*rephase T w) 0 1=z
    rw [gram_gauge]; change star (1:ℂ)*(Tᴴ*T) 0 1*u=z; simpa using ha
  have f12 : A 1 2=z := by
    change ((rephase T w)ᴴ*rephase T w) 1 2=z
    rw [gram_gauge]; exact hb
  have f20 : A 2 0=z := by
    change ((rephase T w)ᴴ*rephase T w) 2 0=z
    rw [gram_gauge]; change star v*(Tᴴ*T) 2 0*1=z; simpa using hc
  have H : A.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self _
  have back (i j:L) (h:A i j=z) : A j i=star z := by
    rw [←h]; exact (congrFun (congrFun H.eq j) i).symm
  refine ⟨z,w,hz,hw,?_⟩
  change A=_
  ext i j; fin_cases i <;> fin_cases j
  · exact h0 0
  · exact f01
  · exact back 2 0 f20
  · exact back 0 1 f01
  · exact h0 1
  · exact f12
  · exact f20
  · exact back 1 2 f12
  · exact h0 2
theorem invariance (T:Matrix α L ℂ) (u:L→ℂ) (hu:∀ i,‖u i‖=1) (p:E→ℝ) :
    (Achieves (pairs (rephase T u)) p ↔ Achieves (pairs T) p) ∧
    (Achieves (triples (rephase T u)) p ↔ Achieves (triples T) p) := by
  let v:E→ℂ:=fun i=>u (first i)*u (second i)
  let w:E→ℂ:=fun i=>v i*u (m i)
  have hv(i:E):‖v i‖=1 := by simp [v,hu]
  have hw(i:E):‖w i‖=1 := by simp [w,hv,hu]
  have h2 : pairs (rephase T u) = rephase (pairs T) v := by
    ext x i; simp [pairs,rephase,v]; ring
  have h3 : triples (rephase T u) = rephase (triples T) w := by
    ext x i; simp [triples,Nielsen.TensorInput.append,pairs,rephase,v,w]; ring
  rw [h2,h3]; exact ⟨born_gauge _ _ hv p,born_gauge _ _ hw p⟩
theorem oriented (a b c x y w : ℂ) (hx : ‖x‖=1) (hy:‖y‖=1) (hw:‖w‖=1) :
 (star x*a*y)*(star y*b*w)*(star w*c*x)=a*b*c := by
  calc
    _ = (star x*x)*(star y*y)*(star w*w)*(a*b*c) := by ring
    _ = _ := by rw [starunit hx,starunit hy,starunit hw]; ring
theorem no_real_gauge (z x y w:ℂ) (hn:(z^3).im≠0)
    (hx:‖x‖=1) (hy:‖y‖=1) (hw:‖w‖=1) :
    ¬((star x*z*y).im=0 ∧ (star y*z*w).im=0 ∧ (star w*z*x).im=0) := by
  rintro ⟨h1,h2,h3⟩
  apply hn
  have eq : (star x*z*y)*(star y*z*w)*(star w*z*x)=z^3 := by
    rw [oriented z z z x y w hx hy hw]; ring
  rw [←eq]
  change (Complex.re ((star x*z*y)*(star y*z*w)) * (star w*z*x).im +
    Complex.im ((star x*z*y)*(star y*z*w)) * (star w*z*x).re) = 0
  rw [h3,Complex.mul_im,h1,h2]; ring
#print axioms no_real_gauge
#print axioms canonical
#print axioms invariance
end Nielsen.GaugePhysical
