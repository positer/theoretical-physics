import Grid
import AdaptiveLower
import CommonBias
namespace BandADC
def static {n : ℕ} : (k : ℕ) → (Fin k→ℝ) → (Fin k→Fin n→ℝ) → Policy n k
 | 0,_,_ => .done
 | k+1,c,l => .step (c 0) (l 0) (fun _ => static k (fun j => c j.succ) (fun j => l j.succ))

def IsFixed (p : Policy n k) := ∃ c l, p=static k c l

theorem static_adm {W : ℝ} (c : Fin k→ℝ) (l : Fin k→Fin n→ℝ) :
    Admissible W (static k c l) ↔ ∀j i,l j i∈Set.Icc 0 W := by
  induction k with
  | zero => exact ⟨fun _ j => j.elim0,fun _ => trivial⟩
  | succ k ih =>
    constructor
    · intro h j
      apply Fin.cases (motive := fun j => ∀i,l j i∈Set.Icc 0 W) h.1 _ j
      exact (ih _ _).mp (h.2 (fun _ => 0))
    · intro h
      exact ⟨h 0,fun _ => (ih _ _).mpr (fun j => h j.succ)⟩

theorem static_run (Δ θ : ℝ) (c : Fin k→ℝ) (l : Fin k→Fin n→ℝ) (j : Fin k) (i : Fin n) :
    run Δ θ (static k c l) (zeroErr n k) j i = value Δ (c j+l j i) θ := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    apply Fin.cases (motive := fun j =>
      run Δ θ (static (k+1) c l) (zeroErr n (k+1)) j i = _) _ _ j
    · change raw Δ θ (c 0) (l 0) (fun _ => 0) i = _
      simp only [raw,value,add_zero,add_assoc,add_comm (l 0 i)]
    · intro u
      exact ih _ _ u

noncomputable def fixedWidth (Δ W : ℝ) (K n : ℕ) :=
    max ((Δ/(K:ℝ))/(n:ℝ)) (Δ/(K:ℝ)-W)

theorem fixed_bound_lower {Δ W v : ℝ} (hD : 0<Δ) (_hW : 0≤W)
    {K n : ℕ} (hK : 0<K) (hn : 0<n) (p : Policy n K) (hf : IsFixed p)
    (ha : Admissible W p) (hb : CleanBound Δ v p) : fixedWidth Δ W K n≤v := by
  obtain ⟨c,l,rfl⟩ := hf
  have hl := (static_adm c l).mp ha
  let o := fun z : Fin K × Fin n => c z.1 + l z.1 z.2
  have gap : ∀ x y, Free Δ o x y → y-x≤v := by
    intro x y hg
    have hzero := hb 0 0 rfl
    by_contra hn'
    let s := (y-x-v)/4
    have h₁ : x<x+s := by dsimp [s]; linarith
    have h₂ : x+s≤y-s := by dsimp [s]; linarith
    have h₃ : y-s<y := by dsimp [s]; linarith
    have eq := constant_on_gap hD o hg h₁ h₂ h₃
    have hh : run Δ (x+s) (static K c l) (zeroErr n K) = run Δ (y-s) (static K c l) (zeroErr n K) := by
      funext j i; rw [static_run,static_run]; exact congrFun eq (j,i)
    have hx := hb _ _ hh; dsimp [s] at hx; linarith
  apply max_le
  · obtain ⟨x,y,_,_,d,f⟩ := periodic_gap ((⟨0,hK⟩,⟨0,hn⟩) : Fin K × Fin n) hD o
    simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at d
    rw [div_div]; exact d.trans (gap x y f)
  · obtain ⟨x,y,_,_,d,f⟩ := periodic_gap (⟨0,hK⟩ : Fin K) hD c
    simp only [Fintype.card_fin] at d
    have hh := gap x (y-W) (erode c l hl f)
    linarith

theorem fixed_bound_attain {Δ W : ℝ} (hD : 0<Δ) (hW : 0≤W)
    {K n : ℕ} (hK : 0<K) (hn : 0<n) :
    ∃ p : Policy n K, IsFixed p ∧ Admissible W p ∧ CleanBound Δ (fixedWidth Δ W K n) p := by
  cases n with
  | zero => omega
  | succ k =>
    let δ := Δ/(K:ℝ)
    have hd := div_pos hD (by positivity : 0<(K:ℝ))
    have he : Δ=(K:ℝ)*δ := by dsimp [δ]; field_simp
    obtain ⟨h,hh,hspan,hs,edge⟩ := chooseMesh hd hW k 1 (by norm_num)
      (k+1:ℕ) (by positivity) (by push_cast; rfl)
    let r := fixedWidth Δ W K (k+1)
    have hr : h≤r := hs.trans (le_max_left ..)
    have hdg : δ-(k:ℝ)*h≤r := by simpa [r,δ,fixedWidth] using edge
    let c := fun j : Fin K => fixedOffset k δ h j
    let l := fun (_ : Fin K) (i : Fin (k+1)) => fixedLevel k h i
    refine ⟨static K c l,⟨c,l,rfl⟩,(static_adm c l).mpr (fun _ i => level_adm hh hspan i),?_⟩
    intro x y hy
    apply grid_width hK he hd hr hdg
    intro j i
    simpa only [static_run] using congrFun (congrFun hy j) i

theorem lift_levels {α ι : Type*} (E : α→ℝ) {W : ℝ}
    (hE : Set.Icc 0 W ⊆ Set.range E) (l : ι→ℝ) (hl : ∀i,l i∈Set.Icc 0 W) :
    ∃ a : ι→α, ∀i,E (a i)=l i := by
  choose a ha using fun i => hE (hl i)
  exact ⟨a,ha⟩
end BandADC

