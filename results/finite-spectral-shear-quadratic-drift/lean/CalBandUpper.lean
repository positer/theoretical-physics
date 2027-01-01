import RawInstrument
import CalDiskCore
noncomputable section
namespace CalShear
open PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC RawSection

def selectedRead (α δ : ℝ) (A R : Fin 5→ℂ) : Obs :=
 if δ≤α then fun j => unit (A j) else fun j => unit (A j / R j)

theorem unit_observed (v η a w : ℝ) (Y : ℂ) (hw : v≤w) (he : 0≤η) (hlt : η<v)
    (h : ‖Y - (w:ℂ)*cis a‖ ≤ η) :
  ∃ e : ℝ, |e| ≤ Real.arcsin (η/v) ∧ unit Y = cis (a+e) := by
  have hv := lt_of_le_of_lt he hlt
  obtain ⟨r,e,hr,ee,hi⟩ := relative_polar ((w:ℂ)*cis a) Y v η he hlt (by simpa [Real.norm_eq_abs,abs_of_pos (hv.trans_le hw)] using hw) h
  exact ⟨e,ee,by rw [hi]; simp only [unit_mul,unit_pos _ (hv.trans_le hw),unit_pos _ hr,unit_cis,one_mul,mul_one,cis_add]⟩

/-- If |b_j|≤δ is the calibration band for the unknown but shared source
phase after removing known carriers, one direct read or the shared ratio
according to δ yields the upper radius. Reference receiver drift may be a
second arbitrary quadratic polynomial. No independent-copy assumption. -/
theorem band_observed (s : ℕ→ℤ) (v η δ a b d a' b' d' y : ℝ)
  (A R : Fin 5→ℂ) (φ w : Fin 5→ℝ) (hw : ∀ j, v≤w j) (he : 0≤η) (hlt : η<v)
  (hp : ∀ j, |φ j|≤δ)
  (hA : ∀ j, ‖A j-(w j:ℂ)*cis (pol a b d j-enc s y j+φ j)‖≤η)
  (hR : ∀ j, ‖R j-(w j:ℂ)*cis (pol a' b' d' j+φ j)‖≤η) :
  ∃ a₁ b₁ d₁ e, Good e (Real.arcsin (η/v)+min (Real.arcsin (η/v)) δ) ∧
  selectedRead (Real.arcsin (η/v)) δ A R=obsS s a₁ b₁ d₁ y e := by
  choose E eB eA using fun j => unit_observed v η _ _ _ (hw j) he hlt (hA j)
  choose E' eB' eR using fun j => unit_observed v η _ _ _ (hw j) he hlt (hR j)
  by_cases small : δ≤Real.arcsin (η/v)
  · let e : ℕ→ℝ := fun j => if hj : j<5 then φ ⟨j,hj⟩ + E ⟨j,hj⟩ else 0
    refine ⟨a,b,d,e,?_,?_⟩
    · intro j hj
      have h5 : j<5 := by omega
      simp only [e,dif_pos h5,min_eq_right small]
      linarith only [abs_add_le (φ ⟨j,h5⟩) (E ⟨j,h5⟩),hp ⟨j,h5⟩,eB ⟨j,h5⟩]
    · funext j; simp only [selectedRead,if_pos small,obsS,e,dif_pos j.isLt,eA,add_assoc]
  · have hs := le_of_not_ge small
    let e : ℕ→ℝ := fun j => if hj : j<5 then E ⟨j,hj⟩-E' ⟨j,hj⟩ else 0
    refine ⟨a-a',b-b',d-d',e,?_,?_⟩
    · intro j hj
      have h5 : j<5 := by omega
      simp only [e,dif_pos h5,min_eq_left hs]
      linarith only [abs_sub (E ⟨j,h5⟩) (E' ⟨j,h5⟩),eB ⟨j,h5⟩,eB' ⟨j,h5⟩]
    · funext j
      simp only [selectedRead,if_neg small,unit_div,eA,eR,form_div,obsS,e,dif_pos j.isLt]
      congr 1
      unfold pol
      ring
end CalShear
