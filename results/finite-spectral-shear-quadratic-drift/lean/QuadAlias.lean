import QuadNoise
noncomputable section
namespace QuadLC
open PhaseLC RetainedLC SignedLC ClockLC PulseLC

theorem period_cis (t : ℝ) : cis t = 1 ↔ ∃ n : ℤ, t = (n:ℝ)*(2*Real.pi) := by
  rw [cis,Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n,h⟩; refine ⟨n,?_⟩
    have hi := congrArg Complex.im h
    simpa [Complex.mul_im,Complex.mul_re] using hi
  · rintro ⟨n,rfl⟩; refine ⟨n,?_⟩; push_cast; ring

theorem cis_same (u v : ℝ) : cis u=cis v ↔ cis (u-v)=1 := by
  rw [←form_div,div_eq_one_iff_eq (cis_ne _)]

/-- An exact change of quadratic nuisance phases on frames 0,...,n. -/
def fits (g : ℕ→ℝ) (n : ℕ) :=
  ∃ a b d : ℝ,∀ j≤n, cis (g j)=cis (pol a b d j)
def ipol (g : ℕ→ℝ) (t : ℝ) := pol (g 0) ((4*g 1-3*g 0-g 2)/2) ((g 2-2*g 1+g 0)/2) t
theorem interp_head (g : ℕ→ℝ) (j : ℕ) (h : j≤2) : g j=ipol g j := by
  interval_cases j <;> norm_num [ipol,pol] <;> ring
theorem interp_tail (g : ℕ→ℝ) :
    g 3-ipol g 3=delta g 0 ∧ g 4-ipol g 4=3*delta g 0+delta g 1 := by
  norm_num [ipol,pol,delta] <;> constructor <;> ring
theorem fits_criterion (g : ℕ→ℝ) (n : ℕ) (h4 : n≤4) :
    fits g n ↔ ∀ r, r+3≤n → cis (delta g r)=1 := by
  constructor
  · rintro ⟨a,b,d,h⟩ r hn
    have W : stencil (fun j => cis (g j)) r = stencil (fun j => cis (pol a b d j)) r := by
      simp only [stencil,h r (by omega),h (r+1) (by omega),h (r+2) (by omega),h (r+3) hn]
    rw [stencil_angles,stencil_angles] at W
    have zeroD : delta (fun j => pol a b d j) r =0 := by simp [delta,pol]; push_cast; ring
    simpa [zeroD,cis] using W
  · intro h
    refine ⟨g 0,(4*g 1-3*g 0-g 2)/2,(g 2-2*g 1+g 0)/2,?_⟩
    intro j hj
    change cis (g j) = cis (ipol g j)
    by_cases h2 : j≤2
    · exact congrArg cis (interp_head _ _ h2)
    · apply (cis_same _ _).2
      have h3 := h 0 (by omega)
      rcases (show j=3 ∨ j=4 by omega) with rfl|rfl
      · norm_num only [Nat.cast_ofNat]; rwa [(interp_tail g).1]
      · norm_num only [Nat.cast_ofNat]; rw [(interp_tail g).2,cis_add,←cube_cis,h3,h 1 (by omega)]; norm_num

def enc (p : ℕ→ℤ) (x : ℝ) (j : ℕ) := (j:ℝ)*(p j:ℝ)*x
def coeff (p : ℕ→ℤ) (j : ℕ) : ℤ :=
  3*(j+1:ℕ)*p (j+1)+(j+3:ℕ)*p (j+3)-(j:ℤ)*p j-3*(j+2:ℕ)*p (j+2)
theorem code_delta (p : ℕ→ℤ) (x : ℝ) (j : ℕ) : delta (enc p x) j = (coeff p j:ℝ)*x := by
  simp only [delta,enc,coeff]; push_cast; ring
theorem grid_alias (p : ℕ→ℤ) (dx : ℝ) (n : ℕ) (hn : n≤4) :
    fits (enc p dx) n ↔ ∀ r, r+3≤n → ∃ k : ℤ, (coeff p r:ℝ)*dx=k*(2*Real.pi) := by
  rw [fits_criterion _ _ hn]; simp only [code_delta,period_cis]
def binary (p : ℕ→ℤ) := ∀ j,p j=1 ∨ p j= -1
theorem four_code (p : ℕ→ℤ) (h : binary p) :
    coeff p 0 ∈ ({0,6,-6,12,-12}:Finset ℤ) := by
  rcases h 1 with h1|h1 <;> rcases h 2 with h2|h2 <;> rcases h 3 with h3|h3 <;>
    norm_num [coeff,h1,h2,h3]
theorem four_alias (p : ℕ→ℤ) (h : binary p) : fits (enc p (Real.pi/3)) 3 := by
  apply (grid_alias _ _ _ (by decide)).2
  intro r hr; have hr0 : r=0 := by omega
  subst r
  have H := four_code p h
  simp only [Finset.mem_insert,Finset.mem_singleton] at H
  rcases H with h|h|h|h|h
  · exact ⟨0,by rw [h]; norm_num⟩
  · exact ⟨1,by rw [h]; push_cast; ring⟩
  · exact ⟨-1,by rw [h]; push_cast; ring⟩
  · exact ⟨2,by rw [h]; push_cast; ring⟩
  · exact ⟨-2,by rw [h]; push_cast; ring⟩

theorem all_signs_period (p : ℕ→ℤ) (hp : binary p) (n : ℕ) (k : ℤ) :
    fits (enc p ((k:ℝ)*Real.pi)) n := by
  refine ⟨0,(k:ℝ)*Real.pi,0,?_⟩
  intro j _
  apply (cis_same _ _).2; apply (period_cis _).2
  rcases hp j with h|h
  · exact ⟨0,by simp [enc,pol,h]⟩
  · exact ⟨-((j:ℤ)*k),by simp [enc,pol,h]; ring⟩
theorem chosen_alias (dx : ℝ) :
    fits (enc sign dx) 4 ↔ ∃ k : ℤ,dx=(k:ℝ)*Real.pi := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := (grid_alias _ _ _ (by decide)).1 h 1 (by decide)
    have hc : coeff sign 1 = -2 := by decide
    rw [hc] at ht
    refine ⟨-t,?_⟩; push_cast at *; linarith
  · rintro ⟨k,rfl⟩; apply all_signs_period
    intro j; dsimp [sign]; split <;> simp

/-- The proposed lift differs from three times the principal coarse phase by less
than π; all other 2π-integer translates are strictly further away. -/
theorem nearest_unique (C F : ℝ) (hf : |F-3*C|<Real.pi) (k : ℤ) (hk : k≠0) :
    |F-3*C| < |(F+k*(2*Real.pi))-3*C| := by
  by_cases h : 0<k
  · have k1 : (1:ℝ)≤(k:ℝ) := by exact_mod_cast (show 1≤k by omega)
    have b := mul_le_mul_of_nonneg_right k1 (le_of_lt Real.pi_pos)
    obtain ⟨lo,hi⟩ := abs_lt.mp hf
    apply lt_of_lt_of_le hf; apply le_trans _ (le_abs_self _); linarith
  · have k1 : (k:ℝ)≤ -1 := by exact_mod_cast (show k≤ -1 by omega)
    have b := mul_le_mul_of_nonneg_right k1 (le_of_lt Real.pi_pos)
    obtain ⟨lo,hi⟩ := abs_lt.mp hf
    apply lt_of_lt_of_le hf; apply le_trans _ (neg_le_abs _); linarith
end QuadLC
