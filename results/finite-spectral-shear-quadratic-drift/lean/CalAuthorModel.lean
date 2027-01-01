import CalGeneralSpec
noncomputable section
namespace CalShear
open PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC RawSection
open scoped BigOperators
/-- The manuscript class: intrinsic mode amplitude ≥1, direction within
δ of the positive real ray on all four bands and all five frames.
The form in polar coordinates is equivalent to wrapped angle distance ≤δ. -/
def sourceOK (c : Blocks→ℂ) (δ : ℝ) :=
 ∀ (x w : Bool) (j : Fin 5), ∃ A θ : ℝ, 1≤A ∧ |θ|≤δ ∧ sval c x w j=(A:ℂ)*cis θ
def zband : Band := ⟨0,Or.inr (Or.inl rfl)⟩
def dcExact (Y : Full) (v : ℝ) := ∀ (j:Fin 5) (m : Mode) (c : Control),
 Y j m zband c = if (0,0)=m then (40*v:ℝ) else 0
/-- Twenty arbitrary independent complex block coherences subject to PSD.
The one source is common to every control and frame. -/
def Author40 (u : ℕ→ℤ) (g T v η δ : ℝ) (p : ℤ) (exactDC : Bool) (Y : Full) (y : ℝ) :=
 ∃ (h : Disp) (c : Blocks→ℂ) (hc : ∀ b,‖c b‖≤1) (D : QuadLC.Drift),
 known40 D v ∧ y=2*T*(p:ℝ)*g*h.1 ∧ sourceOK c δ ∧ (exactDC=true → dcExact Y v) ∧
 ∀ (j : Fin 5) (m : Mode) (l : Band) (a : Control),
  ‖Y j m l a - actualS u (blockDevice c hc g T h) D T p j m l a‖≤η
def CanAuthor40 (u : ℕ→ℤ) (g T v η δ : ℝ) (p : ℤ) (exactDC : Bool) (r : ℝ) :=
 ∃ F : Full→ℝ, ∀ Y y, Author40 u g T v η δ p exactDC Y y → Near (F Y) y r

theorem author_to_dense (u : ℕ→ℤ) (g T v η δ : ℝ) (p : ℤ) (exactDC : Bool)
 (Y : Full) (y : ℝ) (hT : 0<T) (H : Author40 u g T v η δ p exactDC Y y) :
  F40 u g T v η δ p Y y := by
 obtain ⟨h,c,hc,D,gain,hy,sok,_,noise⟩:=H
 refine ⟨h,blockState baxis c hc,D,gain,hy,?_,noise⟩
 intro j
 obtain ⟨A,θ,hA,hθ,eq⟩:=sok true false j
 refine ⟨A/40,θ,by linarith,hθ,?_⟩
 change bg (blockDevice c hc g T h) T j e2 (-1)=_
 rw [gener_selected _ _ _ _ _ _ hT,eq,cis_add]
 push_cast; ring

theorem source_cfun (ψ : ℕ→ℝ) (δ : ℝ) (hψ : ∀ j : Fin 5, |ψ j|≤δ) : sourceOK (cfun ψ) δ := by
 intro x w j
 refine ⟨1,(sgn w:ℝ)*ψ j,le_rfl,?_,?_⟩
 · cases w <;> simpa [sgn] using hψ j
 · rw [cfun_sval]; simp
end CalShear
