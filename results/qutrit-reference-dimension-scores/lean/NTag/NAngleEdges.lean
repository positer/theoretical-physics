import NTag.NAngleForm
namespace NTag.Qutrit.Res.Coh
noncomputable section
open scoped BigOperators ComplexConjugate
theorem modal_realise (R:ℝ)(w:I3→ℝ)(s:I3→ℂ)(hw:∀i,0≤w i)(hs:∀i,Sq (s i)=1)(hh:∑i,w i=1):
 quadratic (theta R) (fun i=>s i*(w i:ℂ))-1/3 ∈ TrueScores 1 1 R:=by
 let ψ:Matrix I3 (Fin 1) ℂ:=fun i _=>star (diagPhase i)*(Real.sqrt (w i):ℂ)
 let φ:Matrix I3 (Fin 1) ℂ:=fun i _=>star (s i)*(Real.sqrt (w i):ℂ)
 have hψ:frob ψ=1:=by simpa [frob,ψ,map_mul,Complex.star_def,Complex.normSq_ofReal,←sq,phase_unit,Real.sq_sqrt (hw _)] using hh
 have hφ:frob φ=1:=by simpa [frob,φ,map_mul,Complex.star_def,Complex.normSq_ofReal,←sq,hs,Real.sq_sqrt (hw _)] using hh
 have hz:atom ψ φ=fun i=>s i*(w i:ℂ):=by
   funext i
   have hSq:(↑(Real.sqrt (w i)):ℂ)^2=↑(w i):=by exact_mod_cast Real.sq_sqrt (hw i)
   rw [atom,xmat_entry,Fin.sum_univ_one]
   change diagPhase i*((star (diagPhase i)*(↑(Real.sqrt (w i)):ℂ))*star (star (s i)*(↑(Real.sqrt (w i)):ℂ)))=s i*↑(w i)
   rw [star_mul',star_star,show star (↑(Real.sqrt (w i)):ℂ)=↑(Real.sqrt (w i)) by simp [Complex.star_def]]
   calc _ = (diagPhase i*star (diagPhase i))*s i*(↑(Real.sqrt (w i)):ℂ)^2 := by ring
        _ = _ :=by rw [phase_norm,hSq,one_mul]
 have h:=single_val_mem R ψ φ hψ hφ
 change singleC R ψ φ∈_ at h
 simpa only [one_form,hψ,hφ,hz,one_mul] using h
theorem one_basis (R:ℝ):2/3∈TrueScores 1 1 R:=by
 let w:I3→ℝ:=![1,0,0]
 have h:=modal_realise R w (fun _=>1) (by norm_num [w,Fin.forall_fin_succ]) (by simp) (by norm_num [w,Fin.sum_univ_three])
 norm_num [quadratic,arms,w,Fin.sum_univ_three,cis_unit] at h ⊢;exact h
theorem pair_form (t:ℝ)(a:Bool):∃ u:ℂ,Sq u=1 ∧
 quadratic t (if a then ![u/2,0,1/2] else ![u/2,1/2,0])=(1+(if a then Bv t else A t))/2:=by
 let k:=if a then out t else adj t
 obtain ⟨u,hu,hk⟩:=has_phase k
 refine ⟨u,hu,?_⟩
 have hc:=congrArg star hk
 have hU:u*star u=1:=by rw [Complex.star_def,Complex.mul_conj,hu];norm_num
 apply Complex.ofReal_inj.mp
 rw [field_kernel,show kern t=_ from ker_entries t]
 cases a <;> norm_num [k,Bv,A,Fin.sum_univ_three,star_div₀,Complex.star_def,map_mul,map_ofNat] at hk hc hU ⊢ <;> linear_combination (hk+hc+hU)/4
theorem two_site_mem (R:ℝ)(a:Bool):1/6+(if a then Bv (theta R) else A (theta R))/2∈TrueScores 1 1 R:=by
 obtain ⟨u,hu,h⟩:=pair_form (theta R) a
 let w:I3→ℝ:=if a then ![1/2,0,1/2] else ![1/2,1/2,0]
 let s:I3→ℂ:=![u,1,1]
 have Q:=modal_realise R w s (by cases a <;> norm_num [w,Fin.forall_fin_succ]) (by norm_num [s,hu,Fin.forall_fin_succ]) (by cases a <;>norm_num [w,Fin.sum_univ_three])
 have he:(fun i=>s i*(w i:ℂ))=(if a then (![u/2,0,1/2]:I3→ℂ) else ![u/2,1/2,0]):=by
   funext i;cases a <;>fin_cases i <;> norm_num [s,w] <;> ring
 rw [he,h] at Q;convert Q using 1 <;>ring
theorem atom_mass {ψ φ:Matrix I3 (Fin 1) ℂ}:
 (∑i,‖atom ψ φ i‖)^2≤frob ψ*frob φ:=by
 have H:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i:I3=>‖ψ i 0‖) (fun i:I3=>‖φ i 0‖)
 have hn (i:I3):‖diagPhase i‖=1:=by have h:=phase_unit i;rw [Complex.normSq_eq_norm_sq] at h;nlinarith [norm_nonneg (diagPhase i)]
 simpa [atom,xmat_entry,norm_mul,hn,Complex.star_def,frob,←Complex.normSq_eq_norm_sq] using H
end
end NTag.Qutrit.Res.Coh
