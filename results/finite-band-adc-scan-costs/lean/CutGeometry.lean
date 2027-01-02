import Quantizer
namespace BandADC

noncomputable def value (Δ o θ : ℝ) : ℤ := ⌊(θ+o)/Δ⌋
def Cuts (Δ o t : ℝ) : Prop := ∃ z : ℤ, t = z*Δ-o

theorem value_ne_iff {Δ o a b : ℝ} (hD : 0 < Δ) (hab : a ≤ b) :
    value Δ o a ≠ value Δ o b ↔ ∃ t, a<t ∧ t≤b ∧ Cuts Δ o t := by
  constructor
  · intro h
    let z := value Δ o b
    have ha : value Δ o a < z := lt_of_le_of_ne
      (Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hD.le)) h
    have za : (a+o)/Δ < (z:ℝ) := Int.floor_lt.mp ha
    have zb : (z:ℝ) ≤ (b+o)/Δ := Int.floor_le _
    refine ⟨z*Δ-o, ?_, ?_, z,rfl⟩
    · have := (div_lt_iff₀ hD).mp za; linarith
    · have := (le_div_iff₀ hD).mp zb; linarith
  · rintro ⟨t,hat,htb,z,rfl⟩ h
    have az : (a+o)/Δ < (z:ℝ) := (div_lt_iff₀ hD).mpr (by linarith)
    have bz : (z:ℝ) ≤ (b+o)/Δ := (le_div_iff₀ hD).mpr (by linarith)
    have h₁ : value Δ o a < z := Int.floor_lt.mpr az
    have h₂ : z ≤ value Δ o b := Int.le_floor.mpr bz
    omega

noncomputable def nextCut (Δ o a : ℝ) :=
  ((value Δ o a : ℝ)+1)*Δ-o

theorem nextCut_props {Δ : ℝ} (hD : 0 < Δ) (o a : ℝ) :
    a < nextCut Δ o a ∧ nextCut Δ o a ≤ a+Δ ∧ Cuts Δ o (nextCut Δ o a) := by
  have h₁ := (div_lt_iff₀ hD).mp (Int.lt_floor_add_one ((a+o)/Δ))
  have h₂ := (le_div_iff₀ hD).mp (Int.floor_le ((a+o)/Δ))
  change a < ((⌊(a+o)/Δ⌋:ℝ)+1)*Δ-o ∧ ((⌊(a+o)/Δ⌋:ℝ)+1)*Δ-o ≤ a+Δ ∧ _
  refine ⟨by linarith,by linarith, value Δ o a + 1,?_⟩
  simp [nextCut]

theorem unique_cut {Δ o a b : ℝ} (hD : 0 < Δ) (hab : b≤a+Δ)
    {t : ℝ} (hat : a<t) (htb : t≤b) (ht : Cuts Δ o t) :
    t = nextCut Δ o a := by
  obtain ⟨z,rfl⟩ := ht
  have hn := nextCut_props hD o a
  obtain ⟨z',he⟩ := hn.2.2
  have h₁ : (z:ℝ) < (z':ℝ)+1 := by
    apply (lt_of_mul_lt_mul_right (a := Δ) ?_ hD.le)
    rw [add_mul,one_mul]
    linarith [hn.1]
  have h₂ : (z':ℝ) < (z:ℝ)+1 := by
    apply (lt_of_mul_lt_mul_right (a := Δ) ?_ hD.le)
    rw [add_mul,one_mul]
    linarith [hn.2.1]
  have h₃ : z < z'+1 := by exact_mod_cast h₁
  have h₄ : z' < z+1 := by exact_mod_cast h₂
  have heq : z=z' := by omega
  rw [heq,he]

theorem empty_gap (s : Finset ℝ) (a b : ℝ) (hab : a≤b) :
    ∃ x y, a≤x ∧ x≤y ∧ y≤b ∧
    b-a ≤ (s.card+1:ℝ)*(y-x) ∧ (∀ t∈s, ¬ (x<t ∧ t<y)) := by
  classical
  suffices core : ∀ (f : Finset ℝ) (l r : ℝ), l≤r → (∀ t ∈ f, l<t ∧ t<r) →
      ∃ x y, l≤x ∧ x≤y ∧ y≤r ∧ r-l ≤ (f.card+1:ℝ)*(y-x) ∧
        (∀ t∈f, ¬ (x<t ∧ t<y)) by
    let f := s.filter (fun t => a<t ∧ t<b)
    obtain ⟨x,y,ax,xy,yb,hs,free⟩ := core f a b hab (fun t ht => (Finset.mem_filter.mp ht).2)
    refine ⟨x,y,ax,xy,yb,hs.trans ?_,?_⟩
    · apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr xy)
      have hcard : f.card ≤ s.card := Finset.card_le_card (Finset.filter_subset ..)
      exact_mod_cast Nat.add_le_add_right hcard 1
    · intro t ht htxy
      exact free t (Finset.mem_filter.mpr ⟨ht,lt_of_le_of_lt ax htxy.1,lt_of_lt_of_le htxy.2 yb⟩) htxy
  intro f
  induction f using Finset.strongInduction with
  | H f ih =>
    intro l r hlr hin
    by_cases hf : f.Nonempty
    · let m := f.min' hf
      have hm : m∈f := Finset.min'_mem _ _
      have hmin : ∀ t ∈ f, m ≤ t := fun t ht => Finset.min'_le _ _ ht
      have ham := hin m hm
      let g := f.erase m
      have hgsub : g ⊂ f := Finset.erase_ssubset hm
      have hgin : ∀ t ∈ g, m<t ∧ t<r := by
        intro t ht; obtain ⟨hne,htf⟩ := Finset.mem_erase.mp ht
        exact ⟨lt_of_le_of_ne (hmin _ htf) hne.symm,(hin _ htf).2⟩
      obtain ⟨x,y,hx,xy,yr,hg,free⟩ := ih g hgsub m r ham.2.le hgin
      have hcard : (f.card:ℝ) = g.card+1 := by
        exact_mod_cast (Finset.card_erase_add_one hm).symm
      by_cases hwide : m-l ≤ y-x
      · refine ⟨x,y,ham.1.le.trans hx,xy,yr,?_,?_⟩
        · rw [hcard]; linarith
        · intro t ht h
          by_cases htm : t=m
          · subst t; linarith [h.1]
          · exact free t (Finset.mem_erase.mpr ⟨htm,ht⟩) h
      · refine ⟨l,m,le_rfl,ham.1.le,ham.2.le,?_,?_⟩
        · have hmulp : (g.card+1:ℝ)*(y-x) ≤ (g.card+1:ℝ)*(m-l) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          rw [hcard]; linarith
        · intro t ht h; linarith [hmin _ ht,h.2]
    · have : f = ∅ := Finset.not_nonempty_iff_eq_empty.mp hf
      subst f
      exact ⟨l,r,le_rfl,hlr,le_rfl,by simp,by simp⟩

theorem constant_on_gap {Δ x y : ℝ} (hD : 0 < Δ) (offs : ι → ℝ)
    (h : ∀ i t, x<t → t<y → ¬ Cuts Δ (offs i) t)
    {u v : ℝ} (xu : x<u) (uv : u≤v) (vy : v<y) :
    (fun i => value Δ (offs i) u) = (fun i => value Δ (offs i) v) := by
  funext i
  by_contra hn
  obtain ⟨t,hut,htv,hcut⟩ := (value_ne_iff hD uv).mp hn
  exact h i t (xu.trans hut) (htv.trans_lt vy) hcut
end BandADC

