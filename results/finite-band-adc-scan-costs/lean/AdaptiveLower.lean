import Lower
namespace BandADC
noncomputable def firstWidth (Δ W : ℝ) (n : ℕ) := max (Δ/n) (Δ-W)
noncomputable def stepWidth (W : ℝ) (n : ℕ) (w : ℝ) := max (w/(n+1:ℝ)) ((w-W)/2)
noncomputable def widths (W : ℝ) (n : ℕ) (j : ℕ) (w : ℝ) : ℝ :=
  match j with | 0 => w | j+1 => widths W n j (stepWidth W n w)

theorem first_props {Δ W : ℝ} (hD : 0<Δ) (hW : 0≤W) {n : ℕ} (hn : 0<n) :
    0<firstWidth Δ W n ∧ firstWidth Δ W n≤Δ := by
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  exact ⟨(div_pos hD (by positivity : 0<(n:ℝ))).trans_le (le_max_left ..),
    max_le (div_le_self hD.le hn') (by linarith)⟩

theorem step_props {w W : ℝ} (hp : 0<w) (hW : 0≤W) (n : ℕ) :
    0<stepWidth W n w ∧ stepWidth W n w≤w :=
  ⟨(div_pos hp (by positivity)).trans_le (le_max_left ..),
    max_le (div_le_self hp.le (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by linarith)⟩

theorem widths_pos {w W : ℝ} (hp : 0<w) (hW : 0≤W) (n j : ℕ) :
    0<widths W n j w := by
  induction j generalizing w with
  | zero => exact hp
  | succ j ih => exact ih (step_props hp hW n).1

def Flat {n k : ℕ} (Δ : ℝ) (p : Policy n k) (a w : ℝ) :=
  ∃ y : Codes n k, ∀ x ∈ Set.Ioo a (a+w), run Δ x p (zeroErr n k) = y

theorem row_flat {Δ a w : ℝ} (hD : 0<Δ) (hw : 0<w) (c : ℝ) (lev : Fin n→ℝ)
    (hf : Free Δ (fun i => c+lev i) a (a+w)) :
    ∃ y, ∀ x∈Set.Ioo a (a+w), raw Δ x c lev (fun _ => 0) = y := by
  let m := a+w/2
  have hm : a<m ∧ m<a+w := by dsimp [m]; constructor <;> linarith
  refine ⟨raw Δ m c lev (fun _ => 0),?_⟩
  intro x hx
  have he : (fun i => value Δ (c+lev i) x) = (fun i => value Δ (c+lev i) m) := by
    rcases le_total x m with h|h
    · exact constant_on_gap hD _ hf hx.1 h hm.2
    · exact (constant_on_gap hD _ hf hm.1 h hx.2).symm
  funext i
  simpa [raw,value,add_comm c,add_assoc] using congrFun he i

theorem first_gap {Δ W : ℝ} (hD : 0<Δ) {n : ℕ} (hn : 0<n)
    (c : ℝ) (lev : Fin n→ℝ) (hl : ∀i, lev i∈Set.Icc 0 W) :
    ∃ a, Free Δ (fun i => c+lev i) a (a+firstWidth Δ W n) := by
  by_cases h : Δ-W≤Δ/(n:ℝ)
  · obtain ⟨x,y,_,_,hd,hf⟩ := periodic_gap (⟨0,hn⟩ : Fin n) hD (fun i => c+lev i)
    simp only [Fintype.card_fin] at hd
    refine ⟨x,fun i t h₁ h₂ => hf i t h₁ ?_⟩
    rw [firstWidth,max_eq_left h] at h₂
    linarith
  · let a := -c
    refine ⟨a,?_⟩
    intro i t h₁ h₂
    rw [firstWidth,max_eq_right (by linarith : Δ/(n:ℝ)≤Δ-W)] at h₂
    rintro ⟨z,hz⟩
    have hc : Cuts Δ c a := ⟨0,by simp [a]⟩
    exact cut_period_empty hD hc () (t+lev i) (by linarith [(hl i).1])
      (by linarith [(hl i).2]) ⟨z,by linarith⟩

theorem local_gap {Δ W a w : ℝ} (hD : 0<Δ) (hW : 0≤W) (hp : 0<w) (hw : w≤Δ)
    (c : ℝ) (lev : Fin n→ℝ) (hl : ∀i, lev i∈Set.Icc 0 W) :
    ∃ x, a≤x ∧ x+stepWidth W n w≤a+w ∧
      Free Δ (fun i => c+lev i) x (x+stepWidth W n w) := by
  by_cases h : (w-W)/2 ≤ w/(n+1:ℝ)
  · obtain ⟨x,y,ax,_,yb,hd,hf⟩ := restricted_gap hD (by linarith : a≤a+w)
        (by linarith : a+w≤a+Δ) (fun i => c+lev i)
    simp only [Fintype.card_fin,add_sub_cancel_left] at hd
    rw [stepWidth,max_eq_left h]
    exact ⟨x,ax,by linarith,fun i t h₁ h₂ => hf i t h₁ (by linarith)⟩
  · obtain ⟨x,y,ax,_,yb,hd,hf⟩ := restricted_band_gap hD hW (by linarith : a≤a+w)
        (by linarith : a+w≤a+Δ) c lev hl
    rw [stepWidth,max_eq_right (le_of_not_ge h)]
    exact ⟨x,ax,by linarith,fun i t h₁ h₂ => hf i t h₁ (by linarith)⟩

theorem extend_flat {Δ a b w v : ℝ} {n k : ℕ} (c : ℝ) (l : Fin n→ℝ)
    (next : (Fin n→ℤ)→Policy n k) (row : Fin n→ℤ) (hab : a≤b)
    (hb : b+v≤a+w) (hh : ∀x∈Set.Ioo a (a+w), raw Δ x c l (fun _ => 0)=row)
    (hf : Flat Δ (next row) b v) : Flat Δ (.step c l next) b v := by
  obtain ⟨ys,hy⟩ := hf
  refine ⟨Fin.cons row ys,?_⟩
  intro x hx
  have he := hh x ⟨hab.trans_lt hx.1,hx.2.trans_le hb⟩
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact he
  · simp only [run_succ_get,Fin.cons_succ]; change run Δ x (next (raw Δ x c l (fun _ => 0))) (zeroErr n k) i = _
    rw [he]; exact congrFun (hy x hx) i

theorem feedback_local_lower {Δ W : ℝ} (hD : 0<Δ) (hW : 0≤W) (p : Policy n k)
    (hp : Admissible W p) (a w : ℝ) (hw : 0<w) (hlim : w≤Δ) :
    ∃ b, a≤b ∧ b+widths W n k w≤a+w ∧ Flat Δ p b (widths W n k w) := by
  induction p generalizing a w with
  | done =>
    exact ⟨a,le_rfl,le_rfl,Fin.elim0,fun _ _ => rfl⟩
  | @step k c l next ih =>
    obtain ⟨x,ax,xw,hf⟩ := local_gap hD hW hw hlim c l hp.1
    obtain ⟨row,hr⟩ := row_flat hD (step_props hw hW n).1 c l hf
    obtain ⟨b,xb,bv,flat⟩ := ih row (hp.2 row) x (stepWidth W n w)
      (step_props hw hW n).1 ((step_props hw hW n).2.trans hlim)
    exact ⟨b,ax.trans xb,bv.trans xw,extend_flat c l next row xb bv hr flat⟩

theorem feedback_flat {Δ W : ℝ} (hD : 0<Δ) (hW : 0≤W) {n k : ℕ} (hn : 0<n)
    (p : Policy n (k+1)) (hp : Admissible W p) :
    ∃ b, Flat Δ p b (widths W n k (firstWidth Δ W n)) := by
  cases p with
  | step c l next =>
    obtain ⟨x,hf⟩ := first_gap hD hn c l hp.1
    obtain ⟨row,hr⟩ := row_flat hD (first_props hD hW hn).1 c l hf
    obtain ⟨b,xb,bv,flat⟩ := feedback_local_lower hD hW (next row) (hp.2 row) x
      _ (first_props hD hW hn).1 (first_props hD hW hn).2
    exact ⟨b,extend_flat c l next row xb bv hr flat⟩

theorem flat_le_bound {n k : ℕ} {Δ a w v : ℝ} {p : Policy n k}
    (hw : 0<w) (hh : Flat Δ p a w) (hv : CleanBound Δ v p) : w≤v := by
  obtain ⟨y,hy⟩ := hh
  have h₀ := hv 0 0 rfl
  by_contra hc
  let s := (w-v)/4
  have h₁ : a+s∈Set.Ioo a (a+w) := by dsimp [s]; constructor <;> linarith
  have h₂ : a+w-s∈Set.Ioo a (a+w) := by dsimp [s]; constructor <;> linarith
  have hp := hv _ _ ((hy _ h₁).trans (hy _ h₂).symm)
  dsimp [s] at hp; linarith
end BandADC

