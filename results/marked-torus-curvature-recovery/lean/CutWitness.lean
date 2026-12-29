import CutModel
namespace TorusExact
open TorusBridge
noncomputable section
def witnessAt (D B : ℝ) (j : Fin 4) : Prop :=
  ∃ a b c u v w : ℝ, 0<a ∧ 0<a*c-b^2 ∧ (u≠0 ∨ v≠0 ∨ w≠0) ∧
    ∀ i, i≠j → pol D B a b c u v w i=0
theorem witness_every (D B : ℝ) (hd : 0<D) (hb : D<B) (j : Fin 4) : witnessAt D B j := by
  let s := Real.sqrt (3*D/(2*(B+D)))
  have ht : 0<2*(B+D) := by linarith
  have hs0 : 0<s := Real.sqrt_pos.2 (div_pos (by positivity) ht)
  have hs2 : s^2*(2*(B+D))=3*D := by
    dsimp [s]; rw [Real.sq_sqrt (div_nonneg (by positivity) ht.le), div_mul_cancel₀ _ ht.ne']
  have h3 : s^2 < 3/4 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) ht.le]
  have hdet : 0<B*B-D^2 := by nlinarith [mul_pos (sub_pos.mpr hb) (show 0<B+D by linarith)]
  have hab : 0<B := lt_trans hd hb
  fin_cases j
  · refine ⟨3/2,s,1/2,1/2-s^2,s/2,s^2-3/2,by norm_num,by nlinarith,Or.inr (Or.inl (by positivity)),?_⟩
    intro i hi; fin_cases i <;> first | exact (hi rfl).elim | simp [pol,hd.ne']; first | (ring_nf; done) | nlinarith only [hs2]
  · refine ⟨1/2,s,3/2,s^2-3/2,s/2,1/2-s^2,by norm_num,by nlinarith,Or.inr (Or.inl (by positivity)),?_⟩
    intro i hi; fin_cases i <;> first | exact (hi rfl).elim | simp [pol,hd.ne']; first | (ring_nf; done) | nlinarith only [hs2]
  · refine ⟨B,-D,B,1,1,1,hab,by nlinarith,Or.inl one_ne_zero,?_⟩
    intro i hi; fin_cases i <;> first | exact (hi rfl).elim | simp [pol,mul_comm D B]
  · refine ⟨B,D,B,1,-1,1,hab,hdet,Or.inl one_ne_zero,?_⟩
    intro i hi; fin_cases i <;> first | exact (hi rfl).elim | simp [pol,mul_comm D B]
theorem any_three_fail (N : ℕ) (hn : 1≤N) (miss : Fin 4) (y z : X) :
    ∃ G H : Mat, G.PosDef ∧ H.PosDef ∧ G ≠ H ∧
      (∀ j, j ≠ miss → reads N G y j = reads N H z j) ∧
      reads N G y miss ≠ reads N H z miss := by
  obtain ⟨hd,hb⟩ := parameter_range N hn
  obtain ⟨a,b,c,u,v,w,ha,hdet,hnz,hp⟩ := witness_every (D0 N) (B0 N) hd hb miss
  obtain ⟨t,ht,hG,hH⟩ := open_pair a b c u v w ha hdet
  let G := mkM (a+t*u) (b+t*v) (c+t*w)
  let H := mkM (a-t*u) (b-t*v) (c-t*w)
  have ne : G ≠ H := by
    intro e
    have at0 := congrArg (fun M : Mat => M 0 0) e
    have at1 := congrArg (fun M : Mat => M 0 1) e
    have at2 := congrArg (fun M : Mat => M 1 1) e
    change a+t*u=a-t*u at at0
    change b+t*v=b-t*v at at1
    change c+t*w=c-t*w at at2
    rcases hnz with h | h | h
    · exact (mul_ne_zero ht.ne' h) (by linarith only [at0])
    · exact (mul_ne_zero ht.ne' h) (by linarith only [at1])
    · exact (mul_ne_zero ht.ne' h) (by linarith only [at2])
  have eq3 (i : Fin 4) (hi : i ≠ miss) : reads N G y i = reads N H z i := by
    have p := polarization (D0 N) (B0 N) a b c u v w t i
    rw [hp i hi, mul_zero, sub_eq_zero] at p
    have x := reads_polynomial N hn _ _ _ hG.posSemidef y i
    have y1 := reads_polynomial N hn _ _ _ hH.posSemidef z i
    rw [p] at x
    dsimp only [G,H]; linarith only [x,y1]
  refine ⟨G,H,hG,hH,ne,eq3,?_⟩
  intro hm
  apply ne
  apply (measured_psd_iff N hn G H hG.posSemidef hH.posSemidef y z).mp
  funext j
  by_cases e : j=miss
  · simpa only [e] using hm
  · exact eq3 j e
end
#print axioms witness_every
#print axioms any_three_fail
end TorusExact
