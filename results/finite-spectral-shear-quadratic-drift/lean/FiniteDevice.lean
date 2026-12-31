import PhaseLC

noncomputable section
open scoped BigOperators
namespace PhaseLC
abbrev Mode := ℤ × ℤ
abbrev Disp := ℝ × ℝ

def quad (a b c : ℝ) (p : Disp) := a*p.1^2 + 2*b*p.1*p.2+c*p.2^2
def bil (a b c : ℝ) (m : Mode) (h : Disp) :=
  (m.1:ℝ)*(a*h.1 + b*h.2)+(m.2:ℝ)*(b*h.1+c*h.2)
def energy (a b c : ℝ) (k : Mode) (h : Disp) : ℝ :=
  quad a b c ((k.1:ℝ)+h.1,(k.2:ℝ)+h.2)
def enGap (a b c : ℝ) (k m : Mode) (h : Disp) : ℝ :=
  energy a b c k h - energy a b c (k.1-m.1,k.2-m.2) h
theorem shift_energy (a b c : ℝ) (k m : Mode) (h : Disp) :
  enGap a b c k m h = enGap a b c k m (0,0) + 2*bil a b c m h := by
  simp only [enGap,energy,quad,bil]; push_cast; ring
def rhoHat (s : Finset Mode) (M : Mode → Mode → ℂ) (a b c t : ℝ) (m : Mode) (h : Disp) :=
  ∑ k ∈ s, M k (k.1-m.1,k.2-m.2)*cis (-t*enGap a b c k m h)
theorem rho_shift (s : Finset Mode) (M : Mode → Mode → ℂ) (a b c t : ℝ) (m : Mode) (h : Disp) :
  rhoHat s M a b c t m h =
    rhoHat s M a b c t m (0,0) * cis (-(2*t*bil a b c m h)) := by
  simp only [rhoHat,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k hk
  rw [shift_energy a b c k m h, show -t * (enGap a b c k m (0,0) + 2*bil a b c m h)
      = -t*enGap a b c k m (0,0) + -(2*t*bil a b c m h) by ring, cis_add, mul_assoc]
  ring
def dotDisp (m : Mode) (d : Disp) := (m.1:ℝ)*d.1+(m.2:ℝ)*d.2
def translated (M : Mode → Mode → ℂ) (d : Disp) (k l : Mode) : ℂ :=
  cis (-(dotDisp k d))*M k l*cis (dotDisp l d)
theorem translated_entry (M : Mode → Mode → ℂ) (m k : Mode) (d : Disp) :
  translated M d k (k.1-m.1,k.2-m.2) = M k (k.1-m.1,k.2-m.2)*cis (-(dotDisp m d)) := by
  simp only [translated]
  have h : -(dotDisp k d) + dotDisp (k.1-m.1,k.2-m.2) d = -(dotDisp m d) := by
    simp only [dotDisp]; push_cast; ring
  rw [← h,cis_add]; ring
theorem rho_translate (s : Finset Mode) (M : Mode → Mode → ℂ) (a b c t : ℝ) (m : Mode) (h d : Disp) :
  rhoHat s (translated M d) a b c t m h = rhoHat s M a b c t m h * cis (-(dotDisp m d)) := by
  simp only [rhoHat,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k hk; rw [translated_entry]; ring
theorem bil_neg (a b c : ℝ) (m : Mode) (h : Disp) : bil a b c m (-h.1,-h.2) = -bil a b c m h := by
  simp only [bil]; ring
theorem dot_neg (m : Mode) (d : Disp) : dotDisp m (-d.1,-d.2) = -dotDisp m d := by
  simp only [dotDisp]; ring
def physicalRaw (s : Finset Mode) (M : Mode → Mode → ℂ) (a b c t : ℝ) (m : Mode) (h d : Disp) (p q : ℝ) :=
  mix p q (rhoHat s (translated M d) a b c t m h)
    (rhoHat s (translated M (-d.1,-d.2)) a b c t m (-h.1,-h.2))
theorem finite_device (s : Finset Mode) (M : Mode → Mode → ℂ) (a b c t : ℝ) (m : Mode)
    (h d : Disp) (p q : ℝ) : physicalRaw s M a b c t m h d p q =
    raw (rhoHat s M a b c t m (0,0)) (2*t*bil a b c m h) (dotDisp m d) p q := by
  unfold physicalRaw
  rw [rho_translate,rho_translate,rho_shift s M a b c t m h,
      rho_shift s M a b c t m (-h.1,-h.2),bil_neg,dot_neg,neg_neg]
  rw [show -(2*t * -bil a b c m h) = 2*t*bil a b c m h by ring]
  exact control_shift _ _ _ _ _
theorem finite_halfSum (s : Finset Mode) (M : Mode → Mode → ℂ) (a b c t : ℝ) (m : Mode)
    (h d : Disp) (p q : ℝ) : halfSum (physicalRaw s M a b c t m h d p q) =
    C (rhoHat s M a b c t m (0,0)) (2*t*bil a b c m h + dotDisp m d) := by
  rw [finite_device,physical_halfSum]

theorem axis1 (a b c : ℝ) (h : Disp) : bil a b c (1,0) h = a*h.1+b*h.2 := by simp [bil]
theorem axis2 (a b c : ℝ) (h : Disp) : bil a b c (0,1) h = b*h.1+c*h.2 := by simp [bil]
theorem diagonal_step (φ : ℝ) : dotDisp (1,0) (φ,φ) = φ ∧ dotDisp (0,1) (φ,φ) = φ := by simp [dotDisp]
theorem invert_metric (a b c : ℝ) (h k : Disp) (hg : a*c-b^2 ≠ 0)
    (h1 : bil a b c (1,0) h = bil a b c (1,0) k)
    (h2 : bil a b c (0,1) h = bil a b c (0,1) k) : h = k := by
  rw [axis1,axis1] at h1; rw [axis2,axis2] at h2
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (a*c-b^2)*(h.1-k.1)=0 by linear_combination c*h1-b*h2)).resolve_left hg
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (a*c-b^2)*(h.2-k.2)=0 by linear_combination a*h2-b*h1)).resolve_left hg
end PhaseLC
