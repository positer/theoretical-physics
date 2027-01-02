import NTag.NAngleFilter
namespace NTag.Qutrit.Res.Coh
noncomputable section
open scoped BigOperators ComplexConjugate
theorem value_le_one (θ:ℝ):value θ≤1 := by
  have h:Real.sqrt (4-3*(max (Real.cos θ) 0)^2)≤2:=Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith [sq_nonneg (max (Real.cos θ) 0)]⟩
  unfold value;linarith
theorem pure_for_one {r} {R:ℝ} (h:1∈TrueScores r 1 R):
 ∃ (s:ℕ)(f:Fin s→Matrix I3 (Fin r) ℂ)(ψ:Matrix I3 (Fin r) ℂ),IsFilter f ∧ frob ψ=1 ∧ trueContrast 1 R f ψ=1 := by
  obtain ⟨n,s,w,ψ,f,hf,hψ,hw,hs,hv⟩:=h
  have hu (i:Fin n):trueContrast 1 R f (ψ i)≤1:=(filter_pure_bound _ _ _ (hψ i) hf).trans (value_le_one _)
  by_contra! h'
  have hstrict (i:Fin n):trueContrast 1 R f (ψ i)<1 := lt_of_le_of_ne (hu i) (h' s f (ψ i) hf (hψ i))
  obtain ⟨i,hi⟩:∃i,0<w i:=by
    by_contra! hn
    have :=Finset.sum_nonpos (s:=Finset.univ) (fun i _=>hn i);linarith
  have hh:∑i,w i*trueContrast 1 R f (ψ i)<∑i,w i := Finset.sum_lt_sum
    (fun j _=>by simpa using mul_le_mul_of_nonneg_left (hu j) (hw j))
    ⟨i,Finset.mem_univ _,by simpa using mul_lt_mul_of_pos_left (hstrict i) hi⟩
  linarith
theorem equal_vec {K} [Fintype K] (u v:K→ℂ) (hu:en u=1) (hv:en v≤1) (h:ov u v=1):u=v:=by
  have hh:=en_diff u v 1;rw [h,hu] at hh
  simp only [map_one,mul_one,star_one,Complex.one_re,one_mul] at hh
  funext i
  have he:=Finset.single_le_sum (fun j (_:j∈Finset.univ)=>Complex.normSq_nonneg (u j-v j)) (Finset.mem_univ i)
  have hz:Sq (u i-v i)=0:=le_antisymm (by change Sq (u i-v i)≤en (fun j=>u j-v j) at he;linarith) (Complex.normSq_nonneg _)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hz)
theorem perfect_gram {r s} {R:ℝ} (f:Fin s→Matrix I3 (Fin r) ℂ) (ψ:Matrix I3 (Fin r) ℂ) (hf:IsFilter f)
 (hψ:frob ψ=1) (full:trueContrast 1 R f ψ=1):
 ov (vec (rot R*ψ)) (vec (diagD*ψ))=0 ∧
 ∀i j:I3,i≠j→xmat ψ ψ i j=0 := by
  let c:=fun k=>amplitude (rot R) ψ (f k)
  let u:=rot R*ψ
  have he:probs f (rot R) ψ=en c:=rfl
  have hun:en (vec u)=1:=(diag_en _ (rot_unit R) _).trans hψ
  have hh:ov (vec u) (vec (pull f c))=(en c:ℂ):=by change amplitude (rot R) ψ (pull f c)=_;rw [amp_pull'];exact self_ov c
  have cs:=cauchy_ov (vec u) (vec (pull f c));rw [hh,hun,one_mul,en_vec,Complex.normSq_ofReal] at cs
  have hc:en c≤1:=by nlinarith [hf c,sq_nonneg (en c-1)]
  rw [true_eq,he] at full
  have hc1:en c=1:=by linarith [jumps_nn f ψ,probs_nn f diagD ψ]
  have hD:probs f diagD ψ=0:=by linarith [jumps_nn f ψ,probs_nn f diagD ψ]
  have hJ:jumps f ψ=0:=by linarith
  have heq:vec u=vec (pull f c):=equal_vec _ _ hun ((en_vec _).le.trans ((hf c).trans hc)) (hh.trans (by rw [hc1];norm_num))
  have Z (K:Matrix I3 I3 ℂ) (h:probs f K ψ=0):amplitude K ψ u=0 := by
    change ov _ (vec u)=_;rw [heq];change amplitude K ψ (pull f c)=_;rw [amp_pull']
    apply Complex.normSq_eq_zero.mp;apply le_antisymm _ (Complex.normSq_nonneg _)
    have hh:=cauchy_ov (fun k=>amplitude K ψ (f k)) c;change _≤probs f K ψ*en c at hh; simpa [h] using hh
  constructor
  · rw [ov_rev];change star (amplitude diagD ψ u)=0;rw [Z _ hD,star_zero]
  · intro i j hij
    have h0:probs f (unitEntry j i) ψ=0:=by
      let a:=fun i j:I3=>if i=j then 0 else probs f (unitEntry j i) ψ
      have ha (i j:I3):0≤a i j:=by dsimp [a];split <;> first | exact le_rfl | apply probs_nn
      have p:=Finset.single_le_sum (fun i (_:i∈Finset.univ)=>Finset.sum_nonneg (fun j (_:j∈Finset.univ)=>ha i j)) (Finset.mem_univ i)
      have q:=Finset.single_le_sum (fun j (_:j∈Finset.univ)=>ha i j) (Finset.mem_univ j)
      have b:a i j≤jumps f ψ:=q.trans p;rw [hJ] at b;simpa [a,hij] using le_antisymm b (ha i j)
    have H:=Z _ h0;rw [amplitude_transfer,xmat_entry] at H
    have hx:xmat ψ u i j=star (rotPhase R j)*xmat ψ ψ i j :=by
      rw [xmat_entry,xmat_entry,Finset.mul_sum];apply Finset.sum_congr rfl;intro k _
      simp only [u,rot,Matrix.diagonal_mul,star_mul'];ring
    change xmat ψ u i j=0 at H
    rw [hx] at H;rcases mul_eq_zero.mp H with hn|hn
    · have :=rot_unit R j;simp [star_eq_zero.mp hn,Sq] at this
    · exact hn
theorem moment_zero_of_perfect {r} (R:ℝ) (h:1∈TrueScores r 1 R):
 ∃ψ:Matrix I3 (Fin r) ℂ,frob ψ=1 ∧ moment (theta R) (pop ψ)=0 ∧ ∀i j:I3,i≠j→xmat ψ ψ i j=0 := by
  obtain ⟨s,f,ψ,hf,hp,he⟩:=pure_for_one h
  obtain ⟨H,J⟩:=perfect_gram f ψ hf hp he
  exact ⟨ψ,hp,by rw [←overlap_moment,H,mul_zero],J⟩
end
end NTag.Qutrit.Res.Coh
