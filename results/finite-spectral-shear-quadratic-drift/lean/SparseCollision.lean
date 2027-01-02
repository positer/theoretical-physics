import SparseLower
noncomputable section
namespace Sparse
open CalShear PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC RawSection
/-- A single observed complete array for both signs of every feasible two-polynomial witness. -/
def midY (u : ℕ→ℤ) (g T v η : ℝ) (p : ℤ) : Full :=
  fun j m l c => let w := C40 u g T v p j m l c
                 if l.val=0 then w else w*(Real.cos (Real.arcsin (η/v)):ℂ)

theorem midDC (u : ℕ→ℤ) (g T v η : ℝ) (p : ℤ) : dcExact (midY u g T v η p) v := by
 intro j m c
 exact section40_dc u g T v η 0 p (fun _=>1) j m c

theorem physical_primal (L : Locks) (u : ℕ→ℤ) (g T v η x a b d A B C : ℝ)
 (p : ℤ) (s : ℕ→ℝ) (dc : Bool) (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v)
 (lock : ∀ x w (j:Fin 5), L x w j → s j=0)
 (act : ∀ j:Fin 5, |s j + pol a b d j + enc u x j|≤Real.arcsin (η/v))
 (ref : ∀ j:Fin 5, |s j + pol A B C j|≤Real.arcsin (η/v)) :
 World L u g T v η p dc (midY u g T v η p) x := by
 let φ := fun (n:ℕ)=>s n+pol A B C n
 let ψ := fun (n:ℕ)=>φ n-pol A B C n
 have eqψ (n:ℕ) : ψ n=s n := by dsimp [ψ,φ]; ring
 let k := x/(2*T*(p:ℝ)*g)
 have hpr : (0:ℝ)<p := by exact_mod_cast hp
 have hk : 2*T*(p:ℝ)*g*k=x := by dsimp [k]; field_simp
 refine ⟨(k,k),cfun ψ,(fun i=>coeff_bound _ (by simp) _),shift (D40 T g k v (A-a) (B-b) (C-d)) A B C,fun _ _ _ _=>rfl,hk.symm,cfun_pi _,?_,fun _=>midDC u g T v η p,?_⟩
 · intro x w j hj; refine ⟨1,le_rfl,?_⟩; rw [cfun_sval,eqψ,lock _ _ _ hj]; simp [cis]
 · intro j m l c
   change ‖midY u g T v η p j m l c-actualS u (whole ψ g T (k,k)) (shift (D40 T g k v (A-a) (B-b) (C-d)) A B C) T p j m l c‖≤η
   rw [shifted_truth u φ g T v k (A-a) (B-b) (C-d) A B C p j j.isLt hT _ _ _ l.property c.property,hk]
   unfold midY
   by_cases hl : l.val=0
   · simp [hl,cis,he]
   rw [if_neg hl]
   have α0:=Real.arcsin_nonneg.mpr (div_nonneg he (he.trans hlt.le))
   let θ := (l.val:ℝ)*φ j + (if c.val=(0,0) then 0 else -(l.val:ℝ)*(pol (A-a) (B-b) (C-d) j - enc u x j))
   have go (h : |θ|≤Real.arcsin (η/v)) : ‖C40 u g T v p j m l.val c.val*(Real.cos (Real.arcsin (η/v)):ℂ) - C40 u g T v p j m l.val c.val*cis θ‖≤η := by
     simpa only [min_self] using ref_window (C40 u g T v p j m l.val c.val) v η (Real.arcsin (η/v)) θ
       (C40_bound _ _ _ _ _ _ _ _ hl _ (he.trans hlt.le)) he hlt α0 (by simpa only [min_self] using h)
   apply go
   dsimp only [θ]
   rcases l.property with el|el|el
   · by_cases z:c.val=(0,0)
     · simp only [el,z,ite_true,add_zero,Int.cast_neg,Int.cast_one,neg_one_mul,abs_neg]; exact ref j
     · simp only [el,Int.cast_neg,Int.cast_one,neg_neg,one_mul,neg_one_mul,if_neg z]
       convert (show |-(s j + pol a b d j + enc u x j)|≤Real.arcsin (η/v) by simpa only [abs_neg] using act j) using 2 <;> dsimp [φ,pol] <;> ring
   · exact (hl el).elim
   · by_cases z:c.val=(0,0)
     · simpa [el,z,φ] using ref j
     · simp only [el,Int.cast_one,one_mul,neg_one_mul,if_neg z]
       convert act j using 2 <;> dsimp [φ,pol] <;> ring

/-- The sign-flipped witness reuses exactly the same complex array. -/
theorem primal_lower (L : Locks) (u : ℕ→ℤ) (g T v η y a b d A B C : ℝ)
 (p : ℤ) (s : ℕ→ℝ) (dc : Bool) (r : ℝ) (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v)
 (lock : ∀ x w (j:Fin 5), L x w j → s j=0)
 (act : ∀ j:Fin 5, |s j + pol a b d j + enc u y j|≤Real.arcsin (η/v))
 (ref : ∀ j:Fin 5, |s j + pol A B C j|≤Real.arcsin (η/v)) (short : 4*y≤Real.pi)
 (H : Ach L u g T v η p dc r) : y≤r := by
 obtain ⟨F,f⟩:=H
 have plus:=f _ _ (physical_primal L u g T v η y a b d A B C p s dc hg hT hp he hlt lock act ref)
 have minus:=f _ _ (physical_primal L u g T v η (-y) (-a) (-b) (-d) (-A) (-B) (-C) p (fun j=> -s j) dc hg hT hp he hlt
    (fun xx w j hj=>by simp [lock xx w j hj])
    (fun j=>by convert (show |-(s j+pol a b d j+enc u y j)|≤Real.arcsin (η/v) by simpa only [abs_neg] using act j) using 2 <;> unfold pol enc <;> ring)
    (fun j=>by convert (show |-(s j+pol A B C j)|≤Real.arcsin (η/v) by simpa only [abs_neg] using ref j) using 2 <;> unfold pol <;> ring))
 obtain ⟨k,h⟩:=balls_meet minus plus
 have hh:=lattice_lower (d:=y- -y) (s:=2*y) (by linarith) (by linarith) k
 linarith
#print axioms physical_primal
#print axioms primal_lower
end Sparse
