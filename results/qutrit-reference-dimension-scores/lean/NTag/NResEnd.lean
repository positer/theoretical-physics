import NTag.NResRange
import NTag.NResRotation
namespace NTag.Qutrit.Res
noncomputable section
open scoped BigOperators
/-- Signed single-event difference: diagonal exp(-iR),1,exp(iR) versus
the actual seven-Kraus, 21-setting row-phased Fourier instrument. -/
def trueContrast {r s:ℕ} (p R:ℝ) (f:Fin s→Matrix I3 (Fin r) ℂ) (ψ:Matrix I3 (Fin r) ℂ) :=
  (1-p)*(measure f (branch 1 ψ)).re+
    p*(measure f (branch (Matrix.diagonal (rotPhase R)) ψ)).re-(measure f (physicalOutput ψ)).re
def TrueScores (r:ℕ) (p R:ℝ):Set ℝ:={v | ∃ n s:ℕ,∃ w:Fin n→ℝ,∃ ψ:Fin n→Matrix I3 (Fin r) ℂ,
    ∃ f:Fin s→Matrix I3 (Fin r) ℂ,IsFilter f ∧ (∀ i,frob (ψ i)=1) ∧
    (∀ i,0≤w i) ∧ (∑ i,w i)=1 ∧ (∑ i,w i*trueContrast p R f (ψ i))=v}
theorem equivalent (r:ℕ) (p:ℝ) : TrueScores r p (2*Real.pi/3)=RSet r (1/3-p) := by
  have H {s:ℕ} (f:Fin s→Matrix I3 (Fin r) ℂ) (ψ:Matrix I3 (Fin r) ℂ):
      trueContrast p (2*Real.pi/3) f ψ=actual (1/3-p) f ψ := by
    rw [trueContrast,actual,rotation_matrix,target_phase];ring
  simp only [TrueScores,RSet,H]
theorem below {p:ℝ} (hp:p<1/3) :
  let t:=1/3-p
  IsGreatest (TrueScores 1 p (2*Real.pi/3)) (val1 t) ∧
  IsGreatest (TrueScores 2 p (2*Real.pi/3)) (val2 t) ∧
  IsGreatest (TrueScores 3 p (2*Real.pi/3)) (1-p) ∧
  val1 t<val2 t ∧ val2 t<1-p := by
  dsimp
  have ht:0<1/3-p:=sub_pos.mpr hp
  obtain ⟨h1,h2,h3⟩:=all_max ht.le
  obtain ⟨h4,h5⟩:=hierarchy ht
  rw [equivalent,equivalent,equivalent]
  rw [show 1-p=2/3+(1/3-p) by ring]
  exact ⟨h1,h2,h3,h4,h5⟩
theorem above {p:ℝ} (hl:1/3≤p) (hh:p≤1) {r:ℕ} (a:Fin r):
 IsGreatest (TrueScores r p (2*Real.pi/3)) (2/3) :=by
  rw [equivalent];apply flat a <;> linarith
theorem displays (t:ℝ) :
 val1 t=max (2/3) (max (1/6+c t/2) (4/9+t)) ∧
 val2 t=max (1/3+c t/2) (2/3+t-1/18) := by
  unfold val1 val2 spec
  constructor
  · rw [←max_sub_sub_right,←max_sub_sub_right]
    ring_nf
  · congr 1;ring
end
end NTag.Qutrit.Res
