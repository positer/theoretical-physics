import Quantizer
namespace BandADC
def BiasRecover {n k : ℕ} (Δ d r : ℝ) (p : Policy n k) :=
  ∃ dec : Codes n k → ℝ, ∀ θ b, |b|≤d → |dec (run Δ θ p (fun _ _ => b)) - θ| ≤ r

theorem recover_to_bias {n k : ℕ} {Δ d r : ℝ} {p : Policy n k} :
    Recover Δ d r p → BiasRecover Δ d r p := by
  rintro ⟨dec,h⟩; exact ⟨dec,fun θ b hb => h θ _ (fun _ _ => hb)⟩

theorem bias_recover_iff {n k : ℕ} {Δ d r : ℝ} (hD : 0<Δ) (hd : 0≤d) (hr : 0≤r)
    (p : Policy n k) : BiasRecover Δ d (r+d) p ↔ Recover Δ 0 r p := by
  constructor
  · rintro ⟨dec,h⟩
    refine ⟨dec,?_⟩
    intro x e he
    have ze : e = zeroErr n k := by funext j i; exact abs_nonpos_iff.mp (he j i)
    rw [ze]
    have h₁ := h (x-d) d (by simp [abs_of_nonneg hd])
    have h₂ := h (x-(-d)) (-d) (by simp [abs_of_nonneg hd])
    rw [bias_eq] at h₁ h₂
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h₂).1],by linarith [(abs_le.mp h₁).2]⟩
  · intro h
    exact recover_to_bias ((noise_recover_iff hD hd hr p).mpr h)

theorem bias_noise_floor {n k : ℕ} {Δ d r : ℝ} (hd : 0≤d) (p : Policy n k)
    (h : BiasRecover Δ d r p) : d≤r := by
  obtain ⟨dec,h⟩ := h
  have h₁ := h (0-d) d (by simp [abs_of_nonneg hd])
  have h₂ := h (0-(-d)) (-d) (by simp [abs_of_nonneg hd])
  rw [bias_eq] at h₁ h₂
  linarith [(abs_le.mp h₁).2,(abs_le.mp h₂).1]
end BandADC

