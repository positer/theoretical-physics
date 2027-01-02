import FW.DFT
set_option autoImplicit false
noncomputable section
open Complex
namespace FW
variable {S O:Type*} [Fintype S] [Fintype O]
def bucket (x:S→ℂ) (f:S→Fin 9) (j:Fin 9):ℝ := ∑ s,if f s=j then normSq (x s) else 0
theorem bucket_nn (x:S→ℂ) (f:S→Fin 9) (j:Fin 9):0≤bucket x f j := by
  apply Finset.sum_nonneg; intro s _; split; exact normSq_nonneg _; exact le_rfl
theorem bucket_total (x:S→ℂ) (f:S→Fin 9) : ∑ j,bucket x f j=energy x := by
  unfold bucket; rw [Finset.sum_comm]; simp [energy]
theorem bucket_moment (x:S→ℂ) (f:S→Fin 9) (j:ℕ) :
    poly (bucket x f) j=moment x (fun s=>(f s).val) j := by
  unfold poly bucket moment
  simp only [Complex.ofReal_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s _
  simp [ite_mul,apply_ite Complex.ofReal]
/-- Complete quantum lower bound: arbitrary finite path labels and an arbitrary untouched
    reference can be folded into S, f is the arm's winding. The common readout is arbitrary. -/
theorem no_blind_eight (x:S→ℂ) (f:S→ℕ) (hb:∀ s,f s≤8) (hn:energy x=1)
    (E:Effect S O) : mprob E x f 5 - mprob E x f 8 ≠ 1 := by
  intro h
  let g:S→Fin 9:=fun s=>⟨f s,by have:=hb s;omega⟩
  obtain ⟨h0,h1,h2⟩:=physical_three_zeros x f E hn h
  exact no_distribution (bucket x g) (bucket_nn _ _) (by rw [bucket_total,hn])
      (by rwa [bucket_moment]) (by rwa [bucket_moment]) (by rwa [bucket_moment])
theorem average_bounds (x:S→ℂ) (f:S→ℕ) (hn:energy x=1) (E:Effect S O) (w:ℕ) :
    0≤mprob E x f w ∧ mprob E x f w≤1 := by
  obtain ⟨a,b⟩:=read_bounds E (path x f w 0) (by rw [path_energy,hn])
  obtain ⟨c,d⟩:=read_bounds E (path x f w 3) (by rw [path_energy,hn])
  unfold mprob average sector
  constructor <;> linarith
theorem no_blind_eight_mixed {J:Type*} [Fintype J] (p:J→ℝ) (hn:∀j,0≤p j) (ht:∑ j,p j=1)
    (x:J→S→ℂ) (hN:∀j,energy (x j)=1) (f:S→ℕ) (hb:∀ s,f s≤8) (E:Effect S O) :
    ∑ j,p j*(mprob E (x j) f 5-mprob E (x j) f 8)<1 := by
  classical
  have hpos : ∃ j,0<p j := by
    by_contra! no
    have hi (j:J):p j=0 := le_antisymm (no j) (hn j)
    simp [hi] at ht
  obtain ⟨j,hj⟩:=hpos
  have hle (i:J):mprob E (x i) f 5-mprob E (x i) f 8<1 :=
    lt_of_le_of_ne (by linarith [(average_bounds (x i) f (hN i) E 5).2,(average_bounds (x i) f (hN i) E 8).1])
      (no_blind_eight _ _ hb (hN i) _)
  rw [←ht]
  apply Finset.sum_lt_sum
  · intro i _; simpa using mul_le_mul_of_nonneg_left (hle i).le (hn i)
  · exact ⟨j,Finset.mem_univ _,by simpa using mul_lt_mul_of_pos_left (hle j) hj⟩
end FW
