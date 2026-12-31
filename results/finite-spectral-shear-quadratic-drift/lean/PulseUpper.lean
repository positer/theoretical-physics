import PulseNoiseEndpoint
noncomputable section
namespace PulseLC
open PhaseLC RetainedLC SignedLC ClockLC
variable {A : Type*}

/-- For the actual scalar estimator readX, its positive and negative angular
sidebands recover entries of G and u=Gh, in the fixed axes. Calls to
actual_noisy_readX supply h₁ and h₂ with ε=arcsin(η/v)/(Tp). -/
theorem recovered_entries (P : Device A) (Y : Measured) (T ε : ℝ) (k p : ℤ)
    (hk : k ≠ 0) (m c : Mode)
    (h₁ : |readX Y T p m k c-H P m k c| ≤ ε)
    (h₂ : |readX Y T p m (-k) c-H P m (-k) c| ≤ ε) :
    |(readX Y T p m k c + readX Y T p m (-k) c)/2-
       dotDisp c (metric P.a P.b P.d (torVec m))| ≤ ε ∧
    |(readX Y T p m (-k) c-readX Y T p m k c)/(2*(k:ℝ))-
       dotDisp c (metric P.a P.b P.d P.h)| ≤ ε/|(k:ℝ)| := by
  have hkR : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have ha := mid_noise _ _ _ _ _ h₁ h₂
  have hb := diff_noise _ _ _ _ _ (k:ℝ) hkR h₁ h₂
  have HC : (H P m k c + H P m (-k) c)/2 = dotDisp c (metric P.a P.b P.d (torVec m)) := by
    simp only [H,row,dotDisp,Int.cast_neg]; ring
  have HU : (H P m (-k) c-H P m k c)/(2*(k:ℝ)) = dotDisp c (metric P.a P.b P.d P.h) := by
    simp only [H,row,dotDisp,Int.cast_neg]; field_simp; ring
  rw [HC] at ha; rw [HU] at hb
  exact ⟨ha,hb⟩
end PulseLC
