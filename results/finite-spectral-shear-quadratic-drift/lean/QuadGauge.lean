import QuadAlias
import PulseWitness
noncomputable section
namespace QuadLC
open PhaseLC RetainedLC SignedLC ClockLC PulseLC
variable {A : Type*}

theorem mult_angle (t u : ℝ) (q : ℤ) (h : cis t = cis u) :
    cis ((q:ℝ)*t) = cis ((q:ℝ)*u) := by
  obtain ⟨n,hn⟩ := (period_cis _).1 ((cis_same _ _).1 h)
  apply (cis_same _ _).2; apply (period_cis _).2
  exact ⟨q*n,by push_cast; linear_combination (q:ℝ)*hn⟩
theorem origin_record (s : Finset (Basis A)) (ρ : State s) (n : A → ℤ) (rad : A → ℝ)
    (a b d : ℝ) (h : Disp) (σ t : ℝ) (u v : Disp) (γ : ℝ)
    (m c : Mode) (W : Mask A) (J i : ℕ) (hv : cis (dotDisp m u)=cis (dotDisp m v)) :
    rawSample s ρ n rad a b d h σ t (fun _=>u) (fun _=>γ) W m c J i =
    rawSample s ρ n rad a b d h σ t (fun _=>v) (fun _=>γ) W m c J i := by
  simp only [rawSample,integral]
  apply Finset.sum_congr rfl; intro x hx; apply Finset.sum_congr rfl; intro z hz
  simp only [amplitude,dot_neg,sub_neg_eq_add,cis_add,hv]
def move (O : Disp) (c : Mode) (t : ℝ) : Disp := (O.1 + (c.2:ℝ)*t,O.2+(c.1:ℝ)*t)
theorem move_char (m c : Mode) (O : Disp) (t u : ℝ) (h : cis t=cis u) :
    cis (dotDisp m (move O c t))=cis (dotDisp m (move O c u)) := by
  have ident (r : ℝ) : dotDisp m (move O c r) = dotDisp m O +
      ((m.1*c.2+m.2*c.1:ℤ):ℝ)*r := by simp [dotDisp,move]; ring
  rw [ident,ident,cis_add,cis_add,mult_angle _ _ _ h]
theorem proper_move (O : Disp) (c : Mode) (S : ℕ→ℤ) (p : ℤ) (T δ : ℝ) (j : ℕ) :
    move O c (enc S (2*T*(p:ℝ)*δ) j) =
    affineAt O (vel 0 δ 0 (0,0) (boost (S j*p) c)) ((j:ℝ)*T) := by
  apply Prod.ext <;> simp [move,enc,affineAt,vel,metric,torVec,boost] <;> ring

/-- Same source, same mask and fixed reference for all angles/momenta. A *single* quadratic
per hardware receiver compensates the metric change, not an independent fit to each readout.
Holds for any finite state with momenta in the three atoms; choose the separate bright six-mode
finite state at k=1,J=3 when a non-dark instance is required. -/
theorem raw_modular_gauge (s : Finset (Basis A)) (ρ : State s) (n : A → ℤ) (rad : A → ℝ)
    (g δ σ T : ℝ) (b : ℤ) (S : ℕ→ℤ) (nF : ℕ)
    (admit : fits (enc S (2*T*(b:ℝ)*δ)) nF) (support : ∀ x∈s,x.2∈atoms) :
    ∃ a v d : ℝ, ∀ j≤nF, ∀ (c m : Mode) (O : Disp) (γ : ℝ) (W : Mask A) (J i : ℕ),
      rawSample s ρ n rad g (δ/2) g (0,0) σ ((j:ℝ)*T)
        (fun _=>move O c (pol a v d j)) (fun _=>γ) W m (boost (S j*b) c) J i =
      rawSample s ρ n rad g (-δ/2) g (0,0) σ ((j:ℝ)*T)
        (fun _=>O) (fun _=>γ) W m (boost (S j*b) c) J i := by
  obtain ⟨a,v,d,ha⟩ := admit
  refine ⟨a,v,d,?_⟩
  intro j hj c m O γ W J i
  rw [origin_record _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W J i (move_char m c O _ _ (ha j hj).symm),
      proper_move]
  have e := raw_at_correct_origin s ρ n rad g (-δ/2) g 0 δ 0 0 (0,0) O (boost (S j*b) c) m
      ((j:ℝ)*T) σ γ W J i (fun x hx => offdiag_witness δ x.2 (support x hx))
  simpa only [add_zero,show -δ/2+δ=δ/2 by ring] using e

theorem equal_det (g δ : ℝ) : g*g-(-δ/2)^2=g*g-(δ/2)^2 := by ring
end QuadLC
