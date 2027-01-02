import Upper
namespace BandADC
theorem progression_width {k : ℕ} {x y L R h r : ℝ} (hx : L≤x) (hy : y≤R)
    (hh : h≤r) (edge : R-(L+(k:ℝ)*h)≤r)
    (hc : ∀ i : ℕ, i≤k → ¬(x<L+i*h ∧ L+i*h≤y)) : y-x≤r := by
  induction k generalizing R with
  | zero => simp at edge; linarith
  | succ k ih =>
    by_cases hside : y≤L+(k+1:ℕ)*h
    · apply ih hside
      · push_cast; linarith
      · intro i hi; exact hc i (by omega)
    · have hr : L+(k+1:ℕ)*h≤x := by
        by_contra hn
        exact hc (k+1) le_rfl ⟨lt_of_not_ge hn,le_of_not_ge hside⟩
      linarith

noncomputable def fixedOffset (k : ℕ) (δ h : ℝ) (j : Fin K) := -(j:ℕ)*δ-k*h
noncomputable def fixedLevel (k : ℕ) (h : ℝ) (i : Fin (k+1)) := ((k:ℝ)-(i:ℕ))*h

theorem level_adm {k : ℕ} {h W : ℝ} (hh : 0≤h) (hW : (k:ℝ)*h≤W) (i : Fin (k+1)) :
    fixedLevel k h i ∈ Set.Icc 0 W := by
  have hi : (i.val:ℝ)≤k := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  refine ⟨mul_nonneg (sub_nonneg.mpr hi) hh,?_⟩
  apply le_trans _ hW
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) hh

theorem grid_cut {K k : ℕ} (hK : 0<K) {Δ δ h : ℝ} (he : Δ=(K:ℝ)*δ)
    (m : ℤ) (i : Fin (k+1)) :
    ∃ j : Fin K, Cuts Δ (fixedOffset k δ h j+fixedLevel k h i) ((m:ℝ)*δ+(i:ℕ)*h) := by
  let K' : ℤ := K
  have hp : 0<K' := by dsimp [K']; exact_mod_cast hK
  have hr := Int.emod_nonneg m hp.ne'
  have ht := Int.emod_lt_of_pos m hp
  let j : Fin K := ⟨(m%K').toNat,by omega⟩
  have hr' : (j.val:ℤ) = m%K' := Int.toNat_of_nonneg hr
  have hz : m = (m/K')*K'+j.val := by
    rw [hr']; simpa only [mul_comm,add_comm] using (Int.emod_add_mul_ediv m K').symm
  have hz' : (m:ℝ)=(m/K':ℤ)*(K:ℝ)+(j.val:ℝ) := by exact_mod_cast hz
  refine ⟨j,m/K',?_⟩
  rw [he,hz']
  unfold fixedOffset fixedLevel
  ring

theorem grid_width {K k : ℕ} (hK : 0<K) {Δ δ h r : ℝ} (he : Δ=(K:ℝ)*δ)
    (hd : 0<δ) (hh : h≤r) (edge : δ-(k:ℝ)*h≤r) {x y : ℝ}
    (H : ∀ (j : Fin K) (i : Fin (k+1)),
        value Δ (fixedOffset k δ h j+fixedLevel k h i) x =
        value Δ (fixedOffset k δ h j+fixedLevel k h i) y) : y-x≤r := by
  have hD : 0<Δ := by rw [he]; positivity
  let m := ⌊x/δ⌋
  let L := (m:ℝ)*δ
  have hx : L≤x := (le_div_iff₀ hd).mp (Int.floor_le _)
  have hx' : x<L+δ := by
    have hu := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (x/δ))
    dsimp [L,m]; linarith
  have noCut : ∀ (z : ℤ) (i : Fin (k+1)), ¬(x<(z:ℝ)*δ+(i.val:ℝ)*h ∧
      (z:ℝ)*δ+(i.val:ℝ)*h≤y) := by
    intro z i ha
    obtain ⟨j,hc⟩ := grid_cut hK he z i
    exact ((value_ne_iff hD (ha.1.le.trans ha.2)).mpr ⟨_,ha.1,ha.2,hc⟩) (H j i)
  have hy : y≤L+δ := by
    by_contra hn
    have hn' := noCut (m+1) 0
    simp only [Int.cast_add,Int.cast_one,Fin.val_zero,Nat.cast_zero,zero_mul,add_zero,
      add_mul,one_mul] at hn'
    exact hn' ⟨hx',le_of_not_ge hn⟩
  apply progression_width (k := k) hx hy hh (by linarith : L+δ-(L+k*h)≤r)
  intro i hi; exact noCut m ⟨i,by omega⟩
end BandADC

