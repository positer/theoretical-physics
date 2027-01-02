import CutGeometry
namespace BandADC
def Free (Δ : ℝ) (off : ι → ℝ) (a b : ℝ) := ∀ i t, a<t → t<b → ¬ Cuts Δ (off i) t

theorem next_empty {Δ : ℝ} (hD : 0<Δ) (o a : ℝ) :
    Free Δ (fun _ : Unit => o) a (nextCut Δ o a) := by
  intro _ t hat htb ht
  have he := unique_cut hD (nextCut_props hD o a).2.1 hat htb.le ht
  linarith

theorem cut_period_empty {Δ o a : ℝ} (hD : 0<Δ) (ha : Cuts Δ o a) :
    Free Δ (fun _ : Unit => o) a (a+Δ) := by
  have hnext : nextCut Δ o a = a+Δ := by
    have hp : Cuts Δ o (a+Δ) := by
      obtain ⟨z,rfl⟩ := ha
      refine ⟨z+1,?_⟩; push_cast; ring
    exact (unique_cut hD (le_refl (a+Δ)) (by linarith) le_rfl hp).symm
  rw [← hnext]
  exact next_empty hD o a

theorem erode {Δ W x y : ℝ} (offs : ι → ℝ) (lev : ι → ι' → ℝ)
    (hl : ∀ i j, lev i j ∈ Set.Icc 0 W) (h : Free Δ offs x y) :
    Free Δ (fun z : ι × ι' => offs z.1 + lev z.1 z.2) x (y-W) := by
  rintro ⟨i,j⟩ t h₁ h₂ ⟨z,hz⟩
  apply h i (t+lev i j) (by linarith [(hl i j).1]) (by linarith [(hl i j).2])
  exact ⟨z,by linarith⟩

theorem periodic_gap [Fintype ι] (e : ι) {Δ : ℝ} (hD : 0<Δ) (offs : ι → ℝ) :
    ∃ x y, x≤y ∧ y-x≤Δ ∧ Δ/(Fintype.card ι:ℝ) ≤ y-x ∧ Free Δ offs x y := by
  classical
  let a := -offs e
  let idx := (Finset.univ : Finset ι).erase e
  let s := idx.image (fun i => nextCut Δ (offs i) a)
  have hecut : Cuts Δ (offs e) a := ⟨0,by simp [a]⟩
  obtain ⟨x,y,ax,xy,yb,hg,hfree⟩ := empty_gap s a (a+Δ) (by linarith)
  have hc : s.card+1 ≤ Fintype.card ι := by
    have hc' : idx.card+1 = Fintype.card ι := by
      simp only [← Finset.card_univ]; exact Finset.card_erase_add_one (Finset.mem_univ e)
    have hle : s.card ≤ idx.card := Finset.card_image_le
    omega
  have hpos : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  refine ⟨x,y,xy,by linarith,(div_le_iff₀ hpos).mpr ?_,?_⟩
  · have hc' : (s.card+1:ℝ) ≤ (Fintype.card ι:ℝ) := by exact_mod_cast hc
    have hm := mul_le_mul_of_nonneg_right hc' (sub_nonneg.mpr xy)
    linarith [hg]
  · intro i t hxt hty hcut
    have hat := ax.trans_lt hxt
    have ht := hty.trans_le yb
    by_cases hi : i=e
    · subst i; exact cut_period_empty hD hecut () t hat ht hcut
    · have eq := unique_cut hD (le_refl (a+Δ)) hat ht.le hcut
      have hm : t ∈ s := by
        rw [eq]; apply Finset.mem_image_of_mem
        exact Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩
      exact hfree _ hm ⟨hxt,hty⟩

theorem restricted_gap [Fintype ι] {Δ a b : ℝ} (hD : 0<Δ) (ha : a≤b) (hb : b≤a+Δ)
    (offs : ι → ℝ) :
    ∃ x y, a≤x ∧ x≤y ∧ y≤b ∧ (b-a)/(Fintype.card ι+1:ℝ) ≤ y-x ∧ Free Δ offs x y := by
  classical
  let s := Finset.univ.image (fun i => nextCut Δ (offs i) a)
  obtain ⟨x,y,ax,xy,yb,hg,hfree⟩ := empty_gap s a b ha
  have hc : s.card ≤ Fintype.card ι := by
    simpa only [Finset.card_univ] using Finset.card_image_le
      (s := (Finset.univ : Finset ι)) (f := fun i => nextCut Δ (offs i) a)
  refine ⟨x,y,ax,xy,yb,(div_le_iff₀ (by positivity)).mpr ?_,?_⟩
  · have hc' : (s.card+1:ℝ) ≤ Fintype.card ι+1 := by exact_mod_cast Nat.add_le_add_right hc 1
    have hh := mul_le_mul_of_nonneg_right hc' (sub_nonneg.mpr xy)
    linarith
  · intro i t hxt hty hcut
    have heq := unique_cut hD hb (ax.trans_lt hxt) (hty.le.trans yb) hcut
    have hm : t∈s := by rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact hfree _ hm ⟨hxt,hty⟩

theorem restricted_band_gap {Δ W a b : ℝ} (hD : 0<Δ) (hW : 0≤W)
    (ha : a≤b) (hb : b≤a+Δ) (c : ℝ) (lev : ι→ℝ)
    (hl : ∀ i, lev i∈Set.Icc 0 W) :
    ∃ x y, a≤x ∧ x≤y ∧ y≤b ∧ (b-a-W)/2 ≤ y-x ∧ Free Δ (fun i => c+lev i) x y := by
  by_cases hbig : b-a≤W
  · exact ⟨a,a,le_rfl,le_rfl,ha,by linarith,fun i t ht ht' => by linarith⟩
  have hDW : W<Δ := by linarith
  let t := nextCut Δ c a
  obtain ⟨hat,htD,hct⟩ := nextCut_props hD c a
  change a<t at hat
  change t≤a+Δ at htD
  change Cuts Δ c t at hct
  have gap₁ : Free Δ (fun i => c+lev i) a (t-W) := by
    intro i s h₁ h₂
    rintro ⟨z,hz⟩
    apply next_empty hD c a () (s+lev i) (by linarith [(hl i).1]) (by change s+lev i<t; linarith [(hl i).2])
    exact ⟨z,by linarith⟩
  have gap₂ : Free Δ (fun i => c+lev i) t (t+Δ-W) := by
    intro i s h₁ h₂
    rintro ⟨z,hz⟩
    apply cut_period_empty hD hct () (s+lev i) (by linarith [(hl i).1]) (by linarith [(hl i).2])
    exact ⟨z,by linarith⟩
  by_cases htb : b≤t
  · let y := min b (t-W)
    have hay : a≤y := le_min ha (by linarith)
    refine ⟨a,y,le_rfl,hay,min_le_left _ _,?_,fun i s h₁ h₂ => gap₁ i s h₁
      (h₂.trans_le (min_le_right _ _))⟩
    dsimp [y]; rcases le_total b (t-W) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  · by_cases hwrap : t+Δ-W≤b
    · exact ⟨t,t+Δ-W,hat.le,by linarith,hwrap,by linarith,gap₂⟩
    · by_cases hleft : (b-a-W)/2 ≤ t-W-a
      · exact ⟨a,t-W,le_rfl,by linarith,by linarith,hleft,gap₁⟩
      · exact ⟨t,b,hat.le,by linarith,le_rfl,by linarith,
          fun i s h₁ h₂ => gap₂ i s h₁ (h₂.trans_le (by linarith))⟩
end BandADC

