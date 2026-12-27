import RealKernel
namespace Nielsen.Multiplicity
open Finset Matrix Module LinearMap Nielsen.RealKernel
open scoped Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable section
def inc : Matrix (Edge ι) (ι ⊕ ι) ℝ := fun e k =>
    (if k = Sum.inl e.val.1 then 1 else 0) + (if k = Sum.inr e.val.2 then 1 else 0)
theorem inc_apply (v : (ι ⊕ ι) → ℝ) (e : Edge ι) :
    (inc *ᵥ v) e = v (.inl e.val.1) + v (.inr e.val.2) := by
  classical
  simp [mulVec,dotProduct,inc,add_mul,Finset.sum_add_distrib,ite_mul]
theorem third (hN : 3 ≤ Fintype.card ι) (i j : ι) : ∃ k, k ≠ i ∧ k ≠ j := by
  classical
  by_contra! hh
  have hs : (univ : Finset ι) ⊆ {i,j} := by
    intro k _
    by_cases h : k = i
    · simp [h]
    · simp [hh k h]
  have h := Finset.card_le_card hs
  have h' := Finset.card_insert_le i ({j}: Finset ι)
  simp at h h'
  omega
def alt (ι : Type*) : (ι ⊕ ι) → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
theorem ker_inc (hN : 3 ≤ Fintype.card ι) :
    LinearMap.ker (inc (ι:=ι)).mulVecLin = Submodule.span ℝ {alt ι} := by
  classical
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  ext v
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hz
    have zz (i j : ι) (h : i ≠ j) : v (.inl i) + v (.inr j) = 0 := by
      have h' := congrFun hz (⟨(i,j),h⟩ : Edge ι)
      simpa [Matrix.mulVecLin_apply,inc_apply] using h'
    have l (i : ι) : v (.inl i) = v (.inl i₀) := by
      obtain ⟨k,hi,h0⟩ := third hN i i₀
      linarith [zz i k hi.symm,zz i₀ k h0.symm]
    have r (i : ι) : v (.inr i) = -v (.inl i₀) := by
      obtain ⟨k,hi,-⟩ := third hN i i
      linarith [zz k i hi,l k]
    refine ⟨v (.inl i₀),?_⟩
    funext k
    cases k with
    | inl i => simp [alt, l i]
    | inr i => simp [alt, r i]
  · rintro ⟨c,rfl⟩
    ext e
    simp [inc_apply,alt]
theorem rank_inc (hN : 3 ≤ Fintype.card ι) :
    (inc (ι:=ι)).rank + 1 = 2*Fintype.card ι := by
  classical
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hn : alt ι ≠ 0 := by
    intro h
    have := congrFun h (Sum.inl i₀)
    norm_num [alt] at this
  have rr := (inc (ι:=ι)).mulVecLin.finrank_range_add_finrank_ker
  rw [ker_inc hN,finrank_span_singleton hn,Module.finrank_pi] at rr
  simpa [Matrix.rank, two_mul] using rr
theorem count_edges :
    Fintype.card (Edge ι) = Fintype.card ι * Fintype.card ι - Fintype.card ι := by
  classical
  let eqv : {p : ι × ι // p.1 = p.2} ≃ ι :=
    {toFun := fun p => p.val.1, invFun := fun i => ⟨(i,i), rfl⟩,
     left_inv := by rintro ⟨⟨i,j⟩, h⟩; cases h; rfl, right_inv := by intro; rfl}
  exact (Fintype.card_subtype_compl (fun p : ι×ι => p.1=p.2)).trans (by rw [Fintype.card_prod,Fintype.card_congr eqv])
theorem dim_zero (hN : 3 ≤ Fintype.card ι) :
    Module.finrank ℝ (LinearMap.ker (inc (ι:=ι)).transpose.mulVecLin) =
    (Fintype.card ι)^2 + 1 - 3 * Fintype.card ι := by
  have h := (inc (ι:=ι)).transpose.mulVecLin.finrank_range_add_finrank_ker
  change (inc (ι:=ι)).transpose.rank + _ = _ at h
  rw [Matrix.rank_transpose,Module.finrank_pi,count_edges] at h
  have t := rank_inc hN
  rw [pow_two]; omega
theorem component_left (v : Edge ι → ℝ) (i : ι) :
    (inc.transpose *ᵥ v) (.inl i) = Nielsen.Pairs.row (extz v) i := by
  classical
  change (∑ e, inc e (.inl i) * v e) = _
  rw [← sum_z]
  have hh (j k : ι) : extz (fun e : Edge ι => inc e (.inl i) * v e) j k =
      if j=i then extz v j k else 0 := by
    by_cases a:j=k <;> by_cases b:j=i <;> simp [extz,inc,a,b,eq_comm]
    all_goals intro h; exact False.elim (b h.symm)
  simp_rw [hh]
  simp [Nielsen.Pairs.row]
theorem component_right (v : Edge ι → ℝ) (i : ι) :
    (inc.transpose *ᵥ v) (.inr i) = Nielsen.Pairs.col (extz v) i := by
  classical
  change (∑ e, inc e (.inr i) * v e) = _
  rw [← sum_z]
  have hh (j k : ι) : extz (fun e : Edge ι => inc e (.inr i) * v e) j k =
      if k=i then extz v j k else 0 := by
    by_cases a:j=k <;> by_cases b:k=i <;> simp [extz,inc,a,b,eq_comm]
    all_goals intro h; exact False.elim (b h.symm)
  simp_rw [hh]
  simp [Nielsen.Pairs.col]
theorem zero_iff (v : Edge ι → ℝ) :
    v ∈ LinearMap.ker (inc (ι:=ι)).transpose.mulVecLin ↔
    (∀ i, Nielsen.Pairs.row (extz v) i=0) ∧ (∀ j, Nielsen.Pairs.col (extz v) j=0) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    exact ⟨fun i => (component_left v i).symm.trans (congrFun h (.inl i)), fun i => (component_right v i).symm.trans (congrFun h (.inr i))⟩
  · rintro ⟨hl,hr⟩
    funext k; cases k with
    | inl i => exact (component_left v i).trans (hl i)
    | inr i => exact (component_right v i).trans (hr i)
def summation : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun u => ∑ i, u i
  map_add' := by intro x y; simp [Finset.sum_add_distrib]
  map_smul' := by intro c x; simp [Finset.mul_sum]
abbrev Hspace (ι : Type*) [Fintype ι] := LinearMap.ker (summation (ι:=ι))
theorem dim_mean (hN : 3 ≤ Fintype.card ι) : Module.finrank ℝ (Hspace ι) + 1 = Fintype.card ι := by
  classical
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have sur : Function.Surjective (summation (ι:=ι)) := fun c => ⟨fun i => if i=i₀ then c else 0, by simp [summation]⟩
  have hr := (summation (ι:=ι)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_self,Module.finrank_pi] at hr
  simpa [Hspace,add_comm] using hr
def embed (ε : ℝ) : Hspace ι →ₗ[ℝ] (Edge ι → ℝ) where
  toFun := fun u e => u.val e.val.1+ ε*u.val e.val.2
  map_add' := by intro x y; funext e; change _ + ε*(_+_) = _; simp [mul_add]; ring
  map_smul' := by intro c x; funext e; change c*x.val _+ε*(c*x.val _) = c*_; ring
theorem ext_embed (ε : ℝ) (u : Hspace ι) : extz (embed ε u) = Nielsen.Pairs.shaped 1 ε u.val := by
  funext i j
  by_cases h:i=j <;> simp [extz,embed,Nielsen.Pairs.shaped,Nielsen.Pairs.off,h]
theorem dim_shape (hN : 3 ≤ Fintype.card ι) (ε : ℝ) (hε : ε=1 ∨ ε = -1) :
    Module.finrank ℝ (LinearMap.range (embed (ι:=ι) ε)) + 1 = Fintype.card ι := by
  have inj : Function.Injective (embed (ι:=ι) ε) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro u hu
    have hzero : extz (embed ε u) = (0 : ι → ι → ℝ) := by
      rw [hu]; funext i j; simp [extz]
    rw [ext_embed] at hzero
    have hs : ∑ i, u.val i = 0 := u.property
    have hn : (3:ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
    ext i
    have hr := (Nielsen.Pairs.shaped_marginals 1 ε u.val hs).1 i
    rw [hzero] at hr
    simp [Nielsen.Pairs.row] at hr
    change u.val i = 0
    rcases hε with rfl|rfl <;> exact hr.resolve_left (by linarith only [hn])
  rw [LinearMap.finrank_range_of_inj inj]
  exact dim_mean hN
def uniformL : ℝ →ₗ[ℝ] (Edge ι → ℝ) where
  toFun := fun c _ => c
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
theorem dim_uniform (hN : 3 ≤ Fintype.card ι) :
    Module.finrank ℝ (LinearMap.range (uniformL (ι:=ι)))=1 := by
  classical
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨j,hj,-⟩ := third hN i₀ i₀
  have inj : Function.Injective (uniformL (ι:=ι)) := fun a b h =>
    congrFun h ⟨(j,i₀),hj⟩
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_self]
open Nielsen.Pairs
abbrev Four (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  ℝ × Hspace ι × Hspace ι × LinearMap.ker (inc (ι:=ι)).transpose.mulVecLin
def assemble : Four ι →ₗ[ℝ] (Edge ι → ℝ) where
  toFun := fun u => uniformL u.1 + embed 1 u.2.1 + embed (-1) u.2.2.1 + u.2.2.2.val
  map_add' := by intro x y; simp; abel
  map_smul' := by intro c x; simp [smul_add]; rfl
theorem assemble_surj (hN : 3 ≤ Fintype.card ι) :
    Function.Surjective (assemble (ι:=ι)) := by
  classical
  intro w
  let X := extz w
  obtain ⟨hpos,hu,hv,hr,hc,hh⟩ := all_four_span X hN
  have hz : extz (trim (residue X)) = residue X := by
    funext i j
    by_cases h : i=j
    · subst j; simp [extz,residue,X,off,onesOff,shaped]
    · simp [extz,trim,h]
  let z : LinearMap.ker (inc (ι:=ι)).transpose.mulVecLin :=
    ⟨trim (residue X), (zero_iff _).mpr (by rw [hz]; exact ⟨hr,hc⟩)⟩
  let u : Four ι := ⟨cpart X, ⟨upart X,hu⟩, ⟨vpart X,hv⟩, z⟩
  have ha : assemble u = scale (Fintype.card ι) • w := by
    funext e
    simpa [assemble,u,z,uniformL,embed,shaped,off,onesOff,X,extz,trim,e.property] using (hh e.val.1 e.val.2).symm
  refine ⟨(scale (Fintype.card ι))⁻¹ • u,?_⟩
  rw [map_smul,ha,smul_smul,inv_mul_cancel₀ hpos.ne',one_smul]
theorem direct (hN : 3 ≤ Fintype.card ι) : Function.Bijective (assemble (ι:=ι)) := by
  have he : Module.finrank ℝ (Four ι) = Module.finrank ℝ (Edge ι → ℝ) := by
    simp only [Four,Module.finrank_prod,Module.finrank_self,Module.finrank_pi,dim_zero hN,count_edges]
    have hh := dim_mean hN
    have ht := rank_inc hN
    have k := (inc (ι:=ι)).transpose.mulVecLin.finrank_range_add_finrank_ker
    change (inc (ι:=ι)).transpose.rank + _ = _ at k
    rw [Matrix.rank_transpose,Module.finrank_pi,count_edges,dim_zero hN] at k
    omega
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr (assemble_surj hN),assemble_surj hN⟩
theorem orthogonal_marginals (v : Edge ι → ℝ) :
    v ∈ LinearMap.ker (inc (ι:=ι)).transpose.mulVecLin ↔
      ∀ a : (ι ⊕ ι)→ℝ, v ⬝ᵥ (inc *ᵥ a)=0 := by
  rw [LinearMap.mem_ker]; change inc.transpose *ᵥ v = 0 ↔ _
  constructor
  · intro h a
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,h,zero_dotProduct]
  · intro h
    funext i
    have ht := h (Pi.single i 1)
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at ht
    simpa [dotProduct, Pi.single_apply] using ht
end
end Nielsen.Multiplicity
