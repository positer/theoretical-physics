import NTag.QutritDefect
namespace NTag.Qutrit
noncomputable section
open scoped BigOperators ComplexConjugate
abbrev vec {m n : ℕ} (x:Matrix (Fin m) (Fin n) ℂ) (ia:Fin m × Fin n) := x ia.1 ia.2
theorem en_vec {m n : ℕ} (x:Matrix (Fin m) (Fin n) ℂ) : en (vec x)=frob x := by
  simp [en,vec,frob,Fintype.sum_prod_type]
theorem ov_vec {r} (x y : Matrix I3 (Fin r) ℂ) : ov (vec x) (vec y)=tr0 (xmat x y) := by
  simp [ov,vec,tr0,xmat_entry,Fintype.sum_prod_type]
theorem mix_vec {r} (x y:Matrix I3 (Fin r) ℂ) (w:I3→ℂ) :
    mix (fun ia : I3 × Fin r =>w ia.1) (vec x) (vec y)=∑ i, w i * xmat x y i i := by
  simp [mix,vec,xmat_entry,Finset.mul_sum,Fintype.sum_prod_type,mul_assoc]
theorem actual_defect {r} (ψ φ : Matrix I3 (Fin r) ℂ) (hψ:frob ψ=1) (hφ:frob φ=1)
    (t:ℝ) (ht:tr0 (xmat ψ φ)=(t:ℂ)) :
    Sq (neg (xmat ψ φ))-2*Sq (pos (xmat ψ φ)) ≤ 8*(1-Sq (tr0 (xmat ψ φ))) := by
  let w:=fun ia : I3 × Fin r => star (diagPhase ia.1)
  have hw : ∀ i,Sq (w i)=1 := fun i => by simpa only [w,Sq, Complex.star_def,Complex.normSq_conj] using phase_unit i.1
  have h:=squared_defect w (vec ψ) (vec φ) t ((ov_vec ψ φ).trans ht)
    ((en_vec ψ).trans hψ) ((en_vec φ).trans hφ) hw
  have hn : mix w (vec ψ) (vec φ)=neg (xmat ψ φ) := mix_vec ψ φ (fun j=>star (diagPhase j))
  have hp : mix (fun i=>star (w i)) (vec ψ) (vec φ)=pos (xmat ψ φ) := by
    change mix (fun ia : I3 × Fin r => star (star (diagPhase ia.1))) (vec ψ) (vec φ)=pos (xmat ψ φ)
    simp only [star_star]
    exact mix_vec ψ φ diagPhase
  rw [hn,hp] at h
  rw [ht]; simpa only [Sq,Complex.normSq_ofReal,pow_two] using h
theorem overlap_le {r} (ψ φ : Matrix I3 (Fin r) ℂ) (hψ:frob ψ=1) (hφ:frob φ=1) :
    Sq (tr0 (xmat ψ φ))≤1 := by
  have h:=weighted_cauchy (fun _ : I3 × Fin r=>1) (vec ψ) (vec φ) (by simp [Sq])
  have hh : mix (fun _ : I3 × Fin r=>1) (vec ψ) (vec φ)=ov (vec ψ) (vec φ) := by simp [mix,ov]
  simpa [hh,ov_vec,en_vec,hψ,hφ] using h
theorem one_upper (ψ φ:Matrix I3 (Fin 1) ℂ) (hψ:frob ψ=1) (hφ:frob φ=1)
    (t:ℝ) (ht:tr0 (xmat ψ φ)=(t:ℂ)) :
    score (xmat ψ φ)≤7/9 := score_upper1 _ (overlap_le _ _ hψ hφ)
      (by rw [frob_one,hψ,hφ,one_mul]) (actual_defect _ _ hψ hφ t ht)
end
end NTag.Qutrit
