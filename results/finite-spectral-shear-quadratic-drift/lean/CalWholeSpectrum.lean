import CalBlockSpectrum
noncomputable section
namespace CalShear
open PhaseLC RetainedLC SignedLC ClockLC PulseLC RawSection
open scoped BigOperators

set_option maxHeartbeats 400000 in
theorem whole_spectrum (φ : ℕ→ℝ) (g T : ℝ) (h : Disp) (j : ℕ) (hj : j<5)
  (hT : 0<T) (m : Mode) (l : ℤ) (hl : angular l) :
  bg (whole φ g T h) T j m l = blockSpectrum φ g T h j m l := by
  rw [block_formula _ _ _ _ _ _ _ hl]
  let E := lcEnergy (spinB defaultL) (radialB T freq) g 0 g h (0,0) (1/2)
  let fw (b : Blocks) := cfun φ b/40*cis (-(j*T)*(E (emb baxis (b,true))-E (emb baxis (b,false))))
  let DC : ℂ := if (0,0)=m ∧ l=0 then 1 else 0
  have hdc : (∑ _ : Blocks, if (0,0)=m ∧ l=0 then (2/40:ℂ) else 0)=DC := by
    unfold DC; split_ifs <;> norm_num [Blocks]
  change (∑ i : Blocks, ((if (0,0)=m ∧ l=0 then (2/40:ℂ) else 0)+filter (baxis i=m ∧ signedL defaultL i=l) (fw i)+filter (negc (baxis i)=m ∧ -(signedL defaultL i)=l) (star (fw i))))=_
  simp only [Finset.sum_add_distrib,hdc]
  change DC + _ + _ = DC + _
  rw [add_assoc]; congr 1
  have dir (x w : Bool) : (∑ k : Fin 5, fw (x,w,k)) = posB x w φ g T h j :=
    forward_bright φ x w g T h j hj hT
  change (∑ i : Bool×Bool×Fin 5, filter _ (fw i)) +
         (∑ i : Bool×Bool×Fin 5, filter _ (star (fw i)))=_
  simp only [Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro w _
  change (∑ k : Fin 5, filter ((if x then ax2 else ax1)=m ∧ sgn w=l) (fw (x,w,k)))+
      (∑ k : Fin 5, filter (negc (if x then ax2 else ax1)=m ∧ -sgn w=l) (star (fw (x,w,k))))=_
  unfold filter
  split_ifs <;> simp [dir] <;> rw [← map_sum,dir]
end CalShear
