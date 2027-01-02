import FW.Detector
set_option autoImplicit false
noncomputable section
open Complex
namespace FW
def c : ℝ := Real.sqrt 2 / 2
theorem c_sq : c*c=1/2 := by unfold c; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
theorem cC_sq : (c:ℂ)*(c:ℂ)=1/2 := by rw [←Complex.ofReal_mul,c_sq]; norm_num
theorem coord_bound {S : Type*} [Fintype S] (v : S→ℂ) (j:S) : normSq (v j) ≤ energy v :=
 Finset.single_le_sum (fun i _=> normSq_nonneg (v i)) (Finset.mem_univ j)
theorem two_sq (a b:ℂ) : normSq (a+b) ≤ 2*(normSq a+normSq b) := by
  have H := normSq_nonneg (a-b)
  simp only [normSq_apply,add_re,add_im,sub_re,sub_im] at *
  nlinarith [H]
def read {S : Type*} (j:S) (f:ℂ) : (S→ℂ) →ₗ[ℂ] (Unit→ℂ) where
  toFun v := fun _=> f*v j
  map_add' := by intro; intros; ext; simp [mul_add]
  map_smul' := by intro; intros; ext; simp [mul_left_comm]
def opt {S : Type*} [Fintype S] (j:S) (e:ℂ) (he : ‖e‖=1) : Detector S Unit where
  A := read j c
  B := read j ((c:ℂ)*star e)
  contract a b := by
    simp only [energy,Pi.add_apply,read,LinearMap.coe_mk,AddHom.coe_mk,Finset.univ_unique,Finset.sum_singleton]
    rw [show (c:ℂ)*a j+(c:ℂ)*star e*b j=(c:ℂ)*(a j+star e*b j) by ring,
        normSq_mul, show normSq (c:ℂ)=1/2 by simp [normSq_apply, c_sq]]
    have h := two_sq (a j) (star e*b j)
    rw [normSq_mul, ← Complex.sq_norm (star e),norm_star,he] at h
    have ha := coord_bound a j; have hb := coord_bound b j
    unfold energy at ha hb; linarith
def basis {S : Type*} [DecidableEq S] (j:S) : S→ℂ := fun i=> if i=j then c else 0
theorem basis_normalization {S : Type*} [Fintype S] [DecidableEq S] (j:S) :
    energy (basis j) + energy (basis j) = 1 := by
  classical
  simp [basis,energy,apply_ite Complex.normSq,Complex.normSq_apply,c_sq]
  norm_num
theorem opt_balanced {S : Type*} [DecidableEq S] [Fintype S] (j:S) (e:ℂ) (he:‖e‖=1) :
    prob (opt j e he) (basis j) (e • basis j) = 1 ∧
    prob (opt j e he) (basis j) ((-e) • basis j) = 0 := by
  have hs : star e*e=1 := by change (starRingEnd ℂ) e*e=1; rw [RCLike.conj_mul,he]; norm_num
  have hp : (c:ℂ)*c+(c*star e)*(e*c)=1 := by
    calc _ = (c:ℂ)*c+(c*c)*(star e*e) := by ring
         _ = 1 := by rw [hs,cC_sq]; norm_num
  have hm : (c:ℂ)*c+(c*star e)*((-e)*c)=0 := by
    calc _ = (c:ℂ)*c-(c*c)*(star e*e) := by ring
         _ = 0 := by rw [hs]; ring
  simp only [prob, opt, energy, Pi.add_apply, read, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, basis, ite_true, Finset.univ_unique, Finset.sum_singleton, hp, hm, Complex.normSq_one, Complex.normSq_zero, and_self]
/-- Arbitrary finite reference; attainment needs only one actual doublet state. -/
theorem exists_achiever {R : Type*} [Fintype R] [DecidableEq R] (r:R) (k:ℕ) :
    ∃ (D : Detector (Fin 5 × R) Unit) (a b : Fin 5 × R → ℂ),
      energy a+energy b=1 ∧
      prob D a (loop 5 k b) - prob D a (loop 8 k b)=|Real.sin (2*Real.pi*k/5)| := by
  let j : Fin 5 × R := (3,r)
  let t := z^k
  let d := ‖1-t‖
  have ht : ‖t‖=1 := by simp [t,norm_pow,z_unit]
  have hloop : loop 5 k (basis j) = basis j := by
    funext i
    by_cases h:i=j
    · subst i; simp [j,basis,loop,W,eig,show ζ^60=1 by rw [root_reduce]; norm_num]
    · simp [loop,basis,h]
  by_cases hz:1-t=0
  · refine ⟨opt j 1 (by simp),basis j,basis j,basis_normalization _,?_⟩
    rw [loop8,hloop, ← z_chord]; change _ - prob _ _ (t • _) = ‖1-t‖/2
    have h1 : t=1 := by linear_combination -hz
    simp [h1]
  · have hd : 0<d := norm_pos_iff.mpr hz
    let e := (1-t)/(d:ℂ)
    have he : ‖e‖=1 := by simp [e,d,hz]
    have heq : (d:ℂ)*e=1-t := by dsimp [e]; field_simp [show (d:ℂ)≠0 by exact_mod_cast hd.ne']
    refine ⟨opt j e he,basis j,basis j,basis_normalization _,?_⟩
    rw [loop8,hloop,←z_chord]; change _ - prob _ _ (t • _) = d/2
    rw [prob_chord _ _ _ t e d (by rw [←Complex.sq_norm,ht]; norm_num) heq, (opt_balanced j e he).1,(opt_balanced j e he).2]; ring
theorem mixed_upper {J R O : Type*} [Fintype J] [Fintype R] [Fintype O]
    (D:Detector (Fin 5×R) O) (k:ℕ) (a b:J→Fin 5×R→ℂ)
    (p:J→ℝ) (hp:∀ i,0≤p i) (hm:∑ i,p i=1) (hn:∀i,energy (a i)+energy (b i)=1) :
    ∑ i,p i*(prob D (a i) (loop 5 k (b i))-prob D (a i) (loop 8 k (b i)))
       ≤ |Real.sin (2*Real.pi*k/5)| := by
  calc _ ≤ ∑ i,p i*|Real.sin (2*Real.pi*k/5)| := Finset.sum_le_sum (fun i _=> mul_le_mul_of_nonneg_left (physical_upper D k _ _ (hn i)) (hp i))
       _ = _ := by rw [←Finset.sum_mul,hm,one_mul]
end FW
