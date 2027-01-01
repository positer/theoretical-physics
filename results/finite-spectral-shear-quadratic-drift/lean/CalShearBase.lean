import CalStar
noncomputable section
namespace CalShear
open PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC RawSection
theorem direct_exact (s : ℕ→ℤ) (g T v : ℝ) (p : ℤ) (h : Disp) (D : QuadLC.Drift)
  (hg : ∀ j m l c, D.g j m l c=(12*v:ℝ)) :
  ∃ a b d : ℝ, ∀ j : ℕ, actualS s (dev g h) D T p j e2 (-1) e1
     = (v:ℂ)*cis (pol a b d j - enc s (2*T*(p:ℝ)*g*h.1) j) := by
  let O := fun o θ => originPhase o θ e2 (-1) e1
  refine ⟨O D.o D.α,O D.v D.ω-T*(g+g*h.2),O D.acc D.β,?_⟩
  intro j
  rw [actualS,QuadLC.physical_factor (dev g h) D T (sign j*s j*p) j e2 (-1) e1 (by change (0:ℕ)<3; decide) (star_narrow _ (Or.inl rfl)),
    read_base,hg,hrow,origin_polynomial]
  have hs : sign j=1 ∨ sign j= -1 := by unfold sign; split <;> simp
  have hp : parallel e2 e1=0 := by norm_num [e2,e1,parallel]
  rw [hp]; simp only [e1,Int.cast_one, Int.cast_zero,Int.cast_neg,Int.cast_mul]
  push_cast
  rw [show (1/12:ℂ)*cis (-(j:ℝ)*T*(g+g*h.2)) * (12*(v:ℂ)) =
      (v:ℂ)*cis (-(j:ℝ)*T*(g+g*h.2)) by ring,mul_assoc,←cis_add]
  congr 2
  unfold O pol enc e1
  rcases hs with hs|hs <;> rw [hs] <;> push_cast <;> ring
end CalShear
