import Regular
namespace BandCal
noncomputable section

theorem odd_sum {a s : ℝ} (ha : 0 ≤ a) (hπ : a ≤ Real.pi/2) (hs : 0 ≤ s) (hs' : s ≤ a) :
    1 + Real.cos a ≤ Real.cos s + Real.cos (a-s) := by
  have h1 : |(s-(a-s))/2| ≤ a/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 := near_cos (a:=a/2) (by linarith [Real.pi_pos]) h1
  have h3 : 0 ≤ Real.cos (a/2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith⟩
  have h4 := mul_le_mul_of_nonneg_left h2 h3
  rw [Real.cos_add_cos,show (s+(a-s))/2=a/2 by ring]
  linarith [Real.cos_two_mul (a/2), show Real.cos (2*(a/2)) = Real.cos a by congr 1; ring]

theorem angle_neg_pi (x : ℝ) : Real.cos (x-Real.pi) = -Real.cos x := by
  simp [Real.cos_sub]

theorem width_even {N : ℕ} (hN : 2 ≤ N) (k : ℤ) (hNk : (N:ℤ) = 2*k) :
    Width (gridPoint N) (Real.cos (step N)) := by
  apply transfer_width hN
  have hπ : 2*(k:ℝ)*step N = Real.pi := by
    have ee : (N:ℝ)=2*(k:ℝ) := by exact_mod_cast hNk
    rw [←ee,step_id hN]
  have hc : 0 ≤ Real.cos (step N) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [step_pos hN,Real.pi_pos],step_small hN⟩
  refine ⟨hc,?_,?_⟩
  · intro v
    obtain ⟨j,hj⟩ := near_sample hN v
    refine ⟨j,j+k,?_⟩
    have hshift : sample N (j+k)-v=(sample N j-v)+Real.pi := by
      simp only [sample,Int.cast_add]; linear_combination hπ
    rw [hshift,Real.cos_add_pi]
    linarith [near_cos (by linarith [step_small hN, Real.pi_pos] : step N ≤ Real.pi) hj]
  · refine ⟨step N,0,fun j => ?_⟩
    have h1 := half_cos_upper hN (j-1)
    have h2 := half_cos_upper hN (j-k-1)
    have e1 : (((2*(j-1)+1 : ℤ):ℝ)*step N) = sample N j - step N := by
      simp [sample]; ring
    have e2 : (((2*(j-k-1)+1 : ℤ):ℝ)*step N) = (sample N j-step N)-Real.pi := by
      simp only [sample,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_one]
      linear_combination -hπ
    rw [e1] at h1
    rw [e2,angle_neg_pi] at h2
    simpa using abs_le.mpr ⟨by linarith, h1⟩

theorem width_odd {N : ℕ} (hN : 2 ≤ N) (k : ℤ) (hNk : (N:ℤ) = 2*k+1) :
    Width (gridPoint N) ((1+Real.cos (step N))/2) := by
  apply transfer_width hN
  have hπ : (2*(k:ℝ)+1)*step N = Real.pi := by
    have ee : (N:ℝ)=2*(k:ℝ)+1 := by exact_mod_cast hNk
    rw [←ee,step_id hN]
  have hc : 0 ≤ Real.cos (step N) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [step_pos hN,Real.pi_pos],step_small hN⟩
  refine ⟨by linarith,?_,?_⟩
  · intro v
    obtain ⟨j,hj⟩ := near_sample hN v
    let t := sample N j-v
    obtain ⟨hl,hu⟩ := abs_le.mp hj
    change -step N ≤ t at hl
    change t ≤ step N at hu
    rcases le_total 0 t with h|h
    · refine ⟨j,j+k,?_⟩
      have e : sample N (j+k)-v=(t-step N)+Real.pi := by
        dsimp [t,sample]; push_cast; linear_combination hπ
      rw [e,Real.cos_add_pi,←Real.cos_neg (t-step N)]
      rw [show -(t-step N)=step N-t by ring]
      change _ ≤ Real.cos t - _
      linarith [odd_sum (step_pos hN).le (step_small hN) h hu]
    · refine ⟨j,j+k+1,?_⟩
      have e : sample N (j+k+1)-v=(step N-(-t))+Real.pi := by
        dsimp [t,sample]; push_cast; linear_combination hπ
      rw [e,Real.cos_add_pi]
      change _ ≤ Real.cos t - _
      have hh := odd_sum (step_pos hN).le (step_small hN) (by linarith : 0 ≤ -t) (by linarith : -t ≤ step N)
      rw [Real.cos_neg] at hh
      linarith
  · refine ⟨0,(1-Real.cos (step N))/2,fun j => ?_⟩
    have h := half_cos_upper hN (j-k-1)
    have e : (((2*(j-k-1)+1 : ℤ):ℝ)*step N) = sample N j-Real.pi := by
      dsimp [sample]; push_cast; linear_combination -hπ
    rw [e,angle_neg_pi] at h
    rw [sub_zero, abs_le]
    constructor <;> linarith [Real.cos_le_one (sample N j)]

def gamma (N : ℕ) : ℝ :=
  if N % 2 = 0 then Real.cos (step N) else (1 + Real.cos (step N))/2

theorem regular_width {N : ℕ} (hN : 2 ≤ N) : Width (gridPoint N) (gamma N) := by
  unfold gamma
  split_ifs with he
  · exact width_even hN (N/2) (by omega)
  · exact width_odd hN (N/2) (by omega)

theorem regular_threshold {N : ℕ} (hN : 2 ≤ N) {p q η : ℝ}
    (hq : 1/2 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) (hη : 0 ≤ η) :
    gridAmb (gridPoint N) p q η ↔ gamma N * thres p q ≤ η :=
  grid_threshold (regular_width hN) hq hqp hp hη

end
end BandCal
