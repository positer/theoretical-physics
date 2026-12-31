import TwirlModel
import TwirlStates

noncomputable section
open scoped BigOperators
namespace SignedLC
open RetainedLC PhaseLC
variable {A : Type*}

/-- Positive character times unmodified conjugated detector; j is the rotation index. -/
def weighted (J j : ℕ) (l : ℤ) (n : A → ℤ) (W : Mask A) (a b : A) : ℂ :=
  (zeta J ^ l)^j * rotated J j n W a b

theorem weighted_entry (J j : ℕ) (hj : 0 < J) (l : ℤ) (n : A → ℤ) (W : Mask A) (a b : A) :
    weighted J j l n W a b = (zeta J ^ (l + (n a - n b)))^j * W a b := by
  have hz := (zeta_primitive J hj).ne_zero (Nat.ne_of_gt hj)
  rw [weighted,rotated_entry J j hj,zpow_add₀ hz,mul_pow,mul_assoc]

theorem signed_avg_entry (J : ℕ) (hj : 0 < J) (l : ℤ) (n : A → ℤ) (W : Mask A) (a b : A) :
    avg J (fun j => weighted J j l n W a b) =
    if (J:ℤ) ∣ (l + (n a - n b)) then W a b else 0 := by
  simp only [avg, weighted_entry J _ hj, ← Finset.sum_mul,cyclic_character_sum J hj]
  have hz : (J:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hj
  split_ifs <;> simp [hz]

def y (s : Finset (Basis A)) (B : Kernel A) (J : ℕ) (l : ℤ) (n : A → ℤ) (W : Mask A) :=
  avg J (fun j => (zeta J ^ l)^j * integral s B (rotated J j n W))

theorem signed_selection (s : Finset (Basis A)) (B : Kernel A) (J : ℕ) (hj : 0 < J)
    (l : ℤ) (n : A → ℤ) (W : Mask A) :
    y s B J l n W = integral s B (fun a b => if (J:ℤ) ∣ l+(n a-n b) then W a b else 0) := by
  have h (j : ℕ) :
      (zeta J ^ l)^j * integral s B (rotated J j n W) = integral s B (weighted J j l n W) := by
    simp only [integral,Finset.mul_sum,weighted]
    apply Finset.sum_congr rfl; intro x hx
    apply Finset.sum_congr rfl; intro z hz
    ring
  simp only [y,h]
  unfold integral
  rw [avg_finset]
  apply Finset.sum_congr rfl; intro x hx
  rw [avg_finset]
  apply Finset.sum_congr rfl; intro z hz
  rw [avg_scale,signed_avg_entry J hj]

/-- Gap of angular labels not of radial labels. Finite J cannot resolve aliases
    l+qJ; the translated-width hypothesis is only a sufficient condition. -/
def exactMask (l : ℤ) (n : A → ℤ) (W : Mask A) : Mask A :=
  fun a b => if n b - n a = l then W a b else 0

theorem unaliased (s : Finset (Basis A)) (B : Kernel A) (J : ℕ) (hj : 0 < J)
    (l : ℤ) (n : A → ℤ) (W : Mask A)
    (narrow : ∀ x ∈ s, ∀ z ∈ s, |l + (n z.1 - n x.1)| < (J:ℤ)) :
    y s B J l n W = integral s B (exactMask l n W) := by
  rw [signed_selection s B J hj]
  unfold integral
  apply Finset.sum_congr rfl; intro x hx
  apply Finset.sum_congr rfl; intro z hz
  have H := narrow_dvd_iff J hj (n := l + n z.1) (n' := n x.1)
      (by rw [show l+n z.1-n x.1=l+(n z.1-n x.1) by ring]; exact narrow x hx z hz)
  have D : (J:ℤ) ∣ l+(n z.1-n x.1) ↔ n x.1 - n z.1 = l := by
    rw [← show l+n z.1-n x.1=l+(n z.1-n x.1) by ring,H]
    omega
  simp only [exactMask, D]

def metric (a b d : ℝ) (h : Disp) : Disp := (a*h.1+b*h.2,b*h.1+d*h.2)
def torVec (m : Mode) : Disp := ((m.1:ℝ),(m.2:ℝ))
def row (a b d : ℝ) (h : Disp) (m : Mode) (l : ℤ) : Disp :=
  ((metric a b d (torVec m)).1 - (l:ℝ)*(metric a b d h).1,
   (metric a b d (torVec m)).2 - (l:ℝ)*(metric a b d h).2)

theorem energy_delta (n : A → ℤ) (rad : A → ℝ) (a b d : ℝ) (h : Disp) (c m : Mode)
    (l : ℤ) (σ : ℝ) (x z : Basis A)
    (hm : (x.2.1-z.2.1,x.2.2-z.2.2) = m) (hl : n x.1 - n z.1 = l) :
    lcEnergy n rad a b d h c σ x - lcEnergy n rad a b d h c σ z =
      lcEnergy n rad a b d h (0,0) σ x - lcEnergy n rad a b d h (0,0) σ z +
      2 * dotDisp c (row a b d h m l) := by
  subst m; subst l
  simp only [lcEnergy,energy,quad,row,metric,torVec,dotDisp]
  push_cast; ring

theorem entry_cov (R : Kernel A) (n : A → ℤ) (rad : A → ℝ) (a b d : ℝ) (h : Disp) (c m : Mode)
    (l : ℤ) (σ t : ℝ) (trans : Disp) (W : Mask A) (x z : Basis A) :
    amplitude R (lcEnergy n rad a b d h c σ) t trans m x z * exactMask l n W z.1 x.1 =
    (amplitude R (lcEnergy n rad a b d h (0,0) σ) t trans m x z * exactMask l n W z.1 x.1) *
      cis (-(2*t*dotDisp c (row a b d h m l))) := by
  by_cases hl : n x.1 - n z.1 = l
  · by_cases hm : (x.2.1-z.2.1,x.2.2-z.2.2) = m
    · simp only [amplitude,hm,ite_true,exactMask,hl]
      rw [energy_delta n rad a b d h c m l σ x z hm hl]
      rw [show -(t*(lcEnergy n rad a b d h (0,0) σ x - lcEnergy n rad a b d h (0,0) σ z +
            2*dotDisp c (row a b d h m l))) - dotDisp m trans =
            (-(t*(lcEnergy n rad a b d h (0,0) σ x - lcEnergy n rad a b d h (0,0) σ z)) - dotDisp m trans) +
            -(2*t*dotDisp c (row a b d h m l)) by ring, cis_add]
      ring
    · simp [amplitude,hm]
  · simp [exactMask,hl]

/-- Raw physical finite density read with signed angular DFT, fixed detector,
time, state, common displacement/branch, and integer boost c. -/
def readout (s : Finset (Basis A)) (ρ : State s) (n : A → ℤ) (rad : A → ℝ)
    (a b d : ℝ) (h : Disp) (c m : Mode) (l : ℤ) (σ t : ℝ) (trans : Disp)
    (J : ℕ) (W : Mask A) :=
  y s (amplitude ρ.entry (lcEnergy n rad a b d h c σ) t trans m) J l n W

theorem readout_cov (s : Finset (Basis A)) (ρ : State s) (n : A → ℤ) (rad : A → ℝ)
    (a b d : ℝ) (h : Disp) (c m : Mode) (l : ℤ) (σ t : ℝ) (trans : Disp)
    (J : ℕ) (hj : 0 < J) (W : Mask A)
    (narrow : ∀ x ∈ s, ∀ z ∈ s, |l + (n z.1 - n x.1)| < (J:ℤ)) :
    readout s ρ n rad a b d h c m l σ t trans J W =
      readout s ρ n rad a b d h (0,0) m l σ t trans J W *
      cis (-(2*t*dotDisp c (row a b d h m l))) := by
  simp only [readout,unaliased s _ J hj l n W narrow,integral,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x hx
  apply Finset.sum_congr rfl; intro z hz
  exact entry_cov ρ.entry n rad a b d h c m l σ t trans W x z

theorem phase_ratio (s : Finset (Basis A)) (ρ : State s) (n : A → ℤ) (rad : A → ℝ)
    (a b d : ℝ) (h : Disp) (c m : Mode) (l : ℤ) (σ t : ℝ) (trans : Disp)
    (J : ℕ) (hj : 0 < J) (W : Mask A)
    (narrow : ∀ x ∈ s, ∀ z ∈ s, |l + (n z.1 - n x.1)| < (J:ℤ))
    (visible : readout s ρ n rad a b d h (0,0) m l σ t trans J W ≠ 0) :
    readout s ρ n rad a b d h c m l σ t trans J W /
      readout s ρ n rad a b d h (0,0) m l σ t trans J W =
      cis (-(2*t*dotDisp c (row a b d h m l))) := by
  rw [readout_cov s ρ n rad a b d h c m l σ t trans J hj W narrow]
  field_simp

/-- Conditional on unwrapped real row data. This does not invert a wrapped phase. -/
def mid (p q : Disp) : Disp := ((p.1+q.1)/2,(p.2+q.2)/2)
def diff (k : ℤ) (p q : Disp) : Disp := ((q.1-p.1)/(2*(k:ℝ)),(q.2-p.2)/(2*(k:ℝ)))

theorem mid_recovers_column (a b d : ℝ) (h : Disp) (m : Mode) (k : ℤ) :
    mid (row a b d h m k) (row a b d h m (-k)) = metric a b d (torVec m) := by
  apply Prod.ext <;> simp only [mid,row,Int.cast_neg] <;> ring

theorem diff_recovers_holonomy_image (a b d : ℝ) (h : Disp) (m : Mode) (k : ℤ) (hk : k ≠ 0) :
    diff k (row a b d h m k) (row a b d h m (-k)) = metric a b d h := by
  have hr : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  apply Prod.ext <;> simp only [diff,row,Int.cast_neg] <;> field_simp <;> ring

theorem metric_axes (a b d : ℝ) :
    metric a b d (torVec (1,0)) = (a,b) ∧ metric a b d (torVec (0,1)) = (b,d) := by
  simp [torVec,metric]

theorem unwrapped_unique {a b d a' b' d' : ℝ} {h h' : Disp} {k : ℤ} (hk : k ≠ 0)
    (H₁ : ∀ l ∈ ({k,-k}:Finset ℤ), row a b d h (1,0) l = row a' b' d' h' (1,0) l)
    (H₂ : ∀ l ∈ ({k,-k}:Finset ℤ), row a b d h (0,1) l = row a' b' d' h' (0,1) l)
    (hg : a*d-b^2 ≠ 0) : a=a' ∧ b=b' ∧ d=d' ∧ h=h' := by
  have A := congrArg₂ mid (H₁ k (by simp)) (H₁ (-k) (by simp))
  have B := congrArg₂ mid (H₂ k (by simp)) (H₂ (-k) (by simp))
  have U := congrArg₂ (diff k) (H₁ k (by simp)) (H₁ (-k) (by simp))
  simp only [mid_recovers_column,(metric_axes _ _ _).1,Prod.mk.injEq] at A
  simp only [mid_recovers_column,(metric_axes _ _ _).2,Prod.mk.injEq] at B
  obtain ⟨rfl,rfl⟩ := A
  obtain ⟨_,rfl⟩ := B
  rw [diff_recovers_holonomy_image _ _ _ _ _ _ hk,diff_recovers_holonomy_image _ _ _ _ _ _ hk] at U
  exact ⟨rfl,rfl,rfl,invert_metric a b d h h' hg (by simpa [axis1,metric] using congrArg Prod.fst U)
    (by simpa [axis2,metric] using congrArg Prod.snd U)⟩
end SignedLC
