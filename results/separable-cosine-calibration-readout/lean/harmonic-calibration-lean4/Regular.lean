import Grid
import Mathlib.Algebra.Order.Round

namespace BandCal
noncomputable section

def step (N : ℕ) := Real.pi / (N:ℝ)
def sample (N : ℕ) (j : ℤ) : ℝ := 2*(j:ℝ)*step N
def gridPoint (N : ℕ) (i : Fin N) : ℝ := sample N i.val

theorem step_pos {N : ℕ} (hN : 2 ≤ N) : 0 < step N :=
  div_pos Real.pi_pos (by exact_mod_cast (by omega : 0<N))
theorem step_id {N : ℕ} (hN : 2 ≤ N) : (N:ℝ)*step N=Real.pi := by
  unfold step; field_simp
theorem step_small {N : ℕ} (hN : 2 ≤ N) : step N ≤ Real.pi/2 := by
  have H : 2 ≤ (N:ℝ) := by exact_mod_cast hN
  have := mul_le_mul_of_nonneg_right H (step_pos hN).le
  linarith [step_id hN]

theorem near_sample {N : ℕ} (hN : 2 ≤ N) (v : ℝ) :
    ∃ j : ℤ, |sample N j-v| ≤ step N := by
  let a := step N
  have ha : 0 < a := step_pos hN
  let t := v / (2*a)
  refine ⟨round t, ?_⟩
  have H := abs_sub_round t
  have hId : sample N (round t)-v = -(t-(round t:ℝ))*(2*a) := by
    dsimp [sample,t,a]
    field_simp [ne_of_gt (step_pos hN)]
    ring
  rw [hId,abs_mul,abs_neg,abs_of_pos (by linarith : 0 < 2*a)]
  exact (mul_le_mul_of_nonneg_right H (by linarith)).trans (by dsimp [a]; ring_nf; rfl)

theorem near_cos {a t : ℝ} (ha : a ≤ Real.pi) (h : |t| ≤ a) :
    Real.cos a ≤ Real.cos t := by
  rw [← Real.cos_abs t]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) ha h

/-- An odd multiple of a half step has distance at least one half step
from every even multiple of π, independent of how the angle was unwrapped. -/
theorem half_cos_upper {N : ℕ} (hN : 2 ≤ N) (j : ℤ) :
    Real.cos (((2*j+1 : ℤ):ℝ)*step N) ≤ Real.cos (step N) := by
  let z : ℤ := 2*j+1
  let s := (z:ℝ)/(2*(N:ℝ))
  let k := round s
  let m : ℤ := z-2*(N:ℤ)*k
  have hm : m ≠ 0 := by
    change 2*j+1-2*(N:ℤ)*k ≠ 0
    rw [mul_assoc]
    omega
  have h1z : (1:ℤ) ≤ |m| := by
    rcases le_total m 0 with h|h
    · rw [abs_of_nonpos h]; omega
    · rw [abs_of_nonneg h]; omega
  have h1 : 1 ≤ |(m:ℝ)| := by exact_mod_cast h1z
  have Npos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have hstep := step_pos hN
  have heq : (m:ℝ) = (s-(k:ℝ))*(2*(N:ℝ)) := by
    dsimp [m,s]; push_cast; field_simp
  have hU : |(m:ℝ)| ≤ (N:ℝ) := by
    rw [heq,abs_mul,abs_of_pos (by linarith : 0 < 2*(N:ℝ))]
    have h := mul_le_mul_of_nonneg_right (abs_sub_round s) (by linarith : 0 ≤ 2*(N:ℝ))
    change _ ≤ _ at h
    dsimp [k]; linarith
  have red : (z:ℝ)*step N=(m:ℝ)*step N+(k:ℝ)*(2*Real.pi) := by
    dsimp [m]; push_cast; linear_combination (2*(k:ℝ))*(step_id hN)
  change Real.cos ((z:ℝ)*step N) ≤ _
  rw [red,Real.cos_add_int_mul_two_pi,←Real.cos_abs ((m:ℝ)*step N)]
  apply Real.cos_le_cos_of_nonneg_of_le_pi hstep.le
  · rw [abs_mul,abs_of_pos hstep]
    exact (mul_le_mul_of_nonneg_right hU hstep.le).trans (step_id hN).le
  · rw [abs_mul,abs_of_pos hstep]
    exact (by simpa using mul_le_mul_of_nonneg_right h1 hstep.le)

/-- Representatives modulo N give exactly the same physical samples. -/
theorem reduce_sample {N : ℕ} (hN : 2 ≤ N) (j : ℤ) :
    ∃ i : Fin N, ∀ u : ℝ, Real.cos (gridPoint N i-u)=Real.cos (sample N j-u) := by
  have hn : (0:ℤ)<(N:ℤ) := by exact_mod_cast (by omega : 0<N)
  let r := j%(N:ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hn.ne'
  have hrN : r < N := Int.emod_lt_of_pos _ hn
  have hi : r.toNat<N := by omega
  let i : Fin N := ⟨r.toNat,hi⟩
  refine ⟨i, fun u => ?_⟩
  have hi' : (i.val:ℝ)=(r:ℝ) := by dsimp [i]; exact_mod_cast Int.toNat_of_nonneg hr0
  have q := Int.emod_add_mul_ediv j (N:ℤ)
  have eqZ : (r:ℝ)+(N:ℝ)*((j/(N:ℤ):ℤ):ℝ)=(j:ℝ) := by exact_mod_cast q
  have eq : sample N j-u=(gridPoint N i-u)+((j/(N:ℤ):ℤ):ℝ)*(2*Real.pi) := by
    dsimp [gridPoint,sample]; push_cast; rw [hi']
    linear_combination -(2*step N)*eqZ + (2*((j/(N:ℤ):ℤ):ℝ))*(step_id hN)
  rw [eq,Real.cos_add_int_mul_two_pi]

theorem transfer_width {N : ℕ} (hN : 2 ≤ N) {γ : ℝ} (h : Width (sample N) γ) :
    Width (gridPoint N) γ := by
  refine ⟨h.nonneg,?_,?_⟩
  · intro a
    obtain ⟨j,k,hjk⟩ := h.spread a
    obtain ⟨i,hi⟩ := reduce_sample hN j
    obtain ⟨l,hl⟩ := reduce_sample hN k
    exact ⟨i,l,by simpa only [hi,hl] using hjk⟩
  · obtain ⟨a,b,hh⟩ := h.fit
    exact ⟨a,b,fun i=> hh i.val⟩

end
end BandCal
