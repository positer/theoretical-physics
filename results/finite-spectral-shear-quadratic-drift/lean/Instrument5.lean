import Trace5
noncomputable section
open RetainedLC PhaseLC SignedLC ClockLC PulseLC QuadLC SwitchLC CalShear RawSection
open scoped BigOperators
namespace S5
theorem registered_unit : ∀q,‖registered q‖≤1 := by intro q; unfold registered reg; split <;> simp
theorem registered_frames (x l:Bool) (j:I) : sval registered x l j=1 := by rw [svalSynth]; exact regSynth j
theorem true_device_entries (C:Blocks→ℂ) (hC:∀q,‖C q‖≤1) (g t:ℝ) (h:Disp) (i j:Label) :
 ((blockDevice C hC g t h).ρ.entry (emb baxis i) (emb baxis j)-
  (blockDevice registered registered_unit g t h).ρ.entry (emb baxis i) (emb baxis j))=diff C i j := rfl
theorem spectral_values (C:Blocks→ℂ) (i j:Label) :
 (∑ k:Label,gram C i k * (if k=j then (1:ℂ) else 0)) =
 (if i=j then (1:ℂ) else 0)*(((‖C j.1-registered j.1‖/40)^2:ℝ):ℂ) := by
 simp [mul_ite,gram_entry]; split <;> simp_all
theorem exact_semantics (A:Mask) (z:ℂ) (r:I→ℝ) (j:I) :
 obs A z r j = if active A j=1 then (r j:ℂ)*z else 1 := by
 rcases activeCases A j with e|e <;> simp [obs,step,e]
theorem witness_readout (A:Mask) (z:Bool→ℂ) (hz:∀l,‖z l‖=1) (g t:ℝ) (ht:0<t)
 (h:Disp) (j:I) (m:Mode) (l:ℤ) (hl:angular l) :
 bg (blockDevice (witness A z) (witness_ok A z hz).1 g t h) t j m l =
 fullSpec (witness A z) g t h j m l :=
 general_spectrum _ _ _ _ _ _ j.isLt ht _ _ hl
end S5
