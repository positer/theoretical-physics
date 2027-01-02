import SparseCollision
import SparseCert
noncomputable section
namespace Sparse
open CalShear PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC RawSection
theorem missing_four_lower (L : Locks) (n : Bool) (m : Fin 5) (g T v η : ℝ) (p : ℤ) (dc : Bool)
 (r:ℝ) (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v)
 (small : Real.arcsin (η/v)<Real.pi/60)
 (hm : ∀x w j,L x w j → j≠m) (feas : Ach L (code n) g T v η p dc r) :
 (cert n m).y * (Real.arcsin (η/v)/(cert n m).D)≤r := by
 let c:=cert n m
 let α:=Real.arcsin (η/v)
 let scale:=α/c.D
 obtain ⟨cD,cy,cb⟩:=cert_feasible n m
 have a0 : 0≤α:=Real.arcsin_nonneg.mpr (div_nonneg he (he.trans hlt.le))
 have cD' : 0<c.D:=cD
 have non : 0≤scale:=div_nonneg a0 cD'.le
 have Dscale : c.D*scale=α:=by dsimp [scale]; field_simp
 change c.y*scale≤r
 apply primal_lower L (code n) g T v η (c.y*scale) (c.a*scale) (c.b*scale) (c.c*scale) (c.A*scale) (c.B*scale) (c.C*scale) p (fun j=>spike m c.s j * scale) dc r hg hT hp he hlt
 · intro x w j hj; simp [spike,Fin.val_ne_of_ne (hm x w j hj)]
 · intro j
   rw [show _ + pol (c.a*scale) (c.b*scale) (c.c*scale) j + enc (code n) (c.y*scale) j =
      (spike m c.s j + pol c.a c.b c.c j + enc (code n) c.y j)*scale by dsimp [pol,enc]; ring,abs_mul,abs_of_nonneg non]
   exact (mul_le_mul_of_nonneg_right (cb j).1 non).trans_eq Dscale
 · intro j
   rw [show _ + pol (c.A*scale) (c.B*scale) (c.C*scale) j =
      (spike m c.s j + pol c.A c.B c.C j)*scale by dsimp [pol]; ring,abs_mul,abs_of_nonneg non]
   exact (mul_le_mul_of_nonneg_right (cb j).2 non).trans_eq Dscale
 · have hh:=mul_le_mul_of_nonneg_right (show 4*c.y≤60*c.D from cy) non
   rw [mul_assoc 60,Dscale] at hh
   change α<Real.pi/60 at small
   linarith
 · exact feas
#print axioms cert_feasible
#print axioms missing_four_lower
end Sparse
