import Fixed
namespace BandADC
noncomputable def row (Δ c : ℝ) (l : Fin n→ℝ) (x : ℝ) := raw Δ x c l (fun _ => 0)
def LocalBound (Δ a w v : ℝ) (p : Policy n k) :=
    ∀ x∈Set.Icc a (a+w), ∀ y∈Set.Icc a (a+w),
       run Δ x p (zeroErr n k) = run Δ y p (zeroErr n k) → y-x≤v

theorem local_row_upper {Δ W w : ℝ} (hD : 0<Δ) (hW : 0≤W) (hw : 0<w)
    {n : ℕ} (hn : 0<n) (a : ℝ) :
    ∃ (c : ℝ) (l : Fin n→ℝ), (∀ i,l i∈Set.Icc 0 W) ∧
      ∀x∈Set.Icc a (a+w), ∀y∈Set.Icc a (a+w), row Δ c l x=row Δ c l y →
        y-x≤stepWidth W n w := by
  cases n with
  | zero => omega
  | succ k =>
    let n := k+1
    let r := stepWidth W n w
    obtain ⟨h,hh,hspan,hs,edge⟩ := chooseMesh hw hW k 2 (by norm_num) ((k+1:ℕ)+1:ℝ)
      (by positivity) (by push_cast; ring)
    let E := (w-(k:ℝ)*h)/2
    let L := a+E
    have he : E≤r := by dsimp [E,r,stepWidth,n]; linarith
    have hr : h≤r := hs.trans (le_max_left ..)
    let c := -L-(k:ℝ)*h
    let l := fixedLevel k h
    refine ⟨c,l,level_adm hh hspan,?_⟩
    intro x hx y hy eqr
    have hc : ∀ i : ℕ, i≤k → ¬(x<L+i*h ∧ L+i*h≤y) := by
      intro i hi hxy
      let j : Fin (k+1) := ⟨i,by omega⟩
      have cut : Cuts Δ (c+l j) (L+i*h) := by
        refine ⟨0,?_⟩; dsimp [c,l,fixedLevel,j]; ring
      have neq := (value_ne_iff hD (hxy.1.le.trans hxy.2)).mpr ⟨_,hxy.1,hxy.2,cut⟩
      apply neq
      simpa [row,raw,value,add_assoc,add_comm c] using congrFun eqr j
    by_cases hleft : y≤L
    · dsimp [L] at hleft; linarith [hx.1]
    · have hlx : L≤x := by
        by_contra hc'
        apply hc 0 (Nat.zero_le _)
        simp only [Nat.cast_zero,zero_mul,add_zero]
        exact ⟨lt_of_not_ge hc',le_of_not_ge hleft⟩
      apply progression_width (k := k) hlx hy.2 hr _ hc
      dsimp [L,E] at *; linarith

theorem posterior {α : Type*} (S : Set ℝ) (f : ℝ→α) (v : ℝ)
    (hp : ∀x∈S,∀y∈S, f x=f y → y-x≤v) :
    ∃ a : α→ℝ, ∀ x∈S, x ∈ Set.Icc (a (f x)) (a (f x)+v) := by
  let F := fun b : α => {z:ℝ | z∈S ∧ f z=b}
  refine ⟨fun b => sInf (F b),?_⟩
  intro x hx
  have hm : x∈F (f x) := ⟨hx,rfl⟩
  have lb : ∀ z∈F (f x), x-v≤z := by
    intro z hz; have := hp z hz.1 x hx hz.2; linarith
  have hd := le_csInf ⟨x,hm⟩ lb
  exact ⟨csInf_le ⟨x-v,lb⟩ hm,by linarith⟩

theorem step_equal_tail {Δ x y : ℝ} {n k : ℕ} (c : ℝ) (l : Fin n→ℝ)
    (next : (Fin n→ℤ)→Policy n k)
    (eq : run Δ x (.step c l next) (zeroErr n (k+1)) =
          run Δ y (.step c l next) (zeroErr n (k+1))) :
    row Δ c l x=row Δ c l y ∧ run Δ x (next (row Δ c l x)) (zeroErr n k) =
      run Δ y (next (row Δ c l x)) (zeroErr n k) := by
  have hr : row Δ c l x = row Δ c l y := congrFun eq 0
  refine ⟨hr,?_⟩
  funext j
  have ht := congrFun eq j.succ
  change run Δ x (next (row Δ c l x)) (zeroErr n k) j =
    run Δ y (next (row Δ c l y)) (zeroErr n k) j at ht
  rwa [← hr] at ht

theorem feedback_local_upper {Δ W : ℝ} (hD : 0<Δ) (hW : 0≤W) {n : ℕ} (hn : 0<n)
    (k : ℕ) (a w : ℝ) (hw : 0<w) :
    ∃ p : Policy n k, Admissible W p ∧ LocalBound Δ a w (widths W n k w) p := by
  induction k generalizing a w with
  | zero =>
    exact ⟨.done,trivial,fun x hx y hy _ => by change y-x≤w; linarith [hx.1,hy.2]⟩
  | succ k ih =>
    obtain ⟨c,l,hl,h⟩ := local_row_upper hD hW hw hn a
    obtain ⟨s,hs⟩ := posterior _ _ _ h
    choose next ha hb using fun z : Fin n→ℤ => ih (s z) _ (step_props hw hW n).1
    refine ⟨.step c l next,⟨hl,ha⟩,?_⟩
    intro x hx y hy hxy
    obtain ⟨heq,ht⟩ := step_equal_tail c l next hxy
    exact hb _ x (hs x hx) y (heq ▸ hs y hy) ht

theorem first_row_upper {Δ W : ℝ} (hD : 0<Δ) (hW : 0≤W) {n : ℕ} (hn : 0<n) :
    ∃ (c : ℝ) (l : Fin n→ℝ), (∀i,l i∈Set.Icc 0 W) ∧
      ∀ x y,row Δ c l x=row Δ c l y → y-x≤firstWidth Δ W n := by
  obtain ⟨_,⟨c,l,rfl⟩,ha,hb⟩ := fixed_bound_attain hD hW (by decide : 0<1) hn
  refine ⟨c 0,l 0,(static_adm c l).mp ha 0,?_⟩
  intro x y he
  have hsym : run Δ x (static 1 c l) (zeroErr n 1) = run Δ y (static 1 c l) (zeroErr n 1) := by
    funext j i
    have hj : j=0 := Subsingleton.elim ..; subst j
    exact congrFun he i
  simpa [fixedWidth,firstWidth] using hb x y hsym

theorem feedback_bound_attain {Δ W : ℝ} (hD : 0<Δ) (hW : 0≤W) {n : ℕ} (hn : 0<n)
    (k : ℕ) : ∃p : Policy n (k+1), Admissible W p ∧
        CleanBound Δ (widths W n k (firstWidth Δ W n)) p := by
  obtain ⟨c,l,hl,h⟩ := first_row_upper hD hW hn
  obtain ⟨s,hs⟩ := posterior Set.univ _ _ (fun x _ y _ => h x y)
  choose next ha hb using fun z : Fin n→ℤ => feedback_local_upper hD hW hn k (s z) _
    (first_props hD hW hn).1
  refine ⟨.step c l next,⟨hl,ha⟩,?_⟩
  intro x y hxy
  obtain ⟨heq,ht⟩ := step_equal_tail c l next hxy
  exact hb _ x (hs x (by trivial)) y (heq ▸ hs y (by trivial)) ht
end BandADC

