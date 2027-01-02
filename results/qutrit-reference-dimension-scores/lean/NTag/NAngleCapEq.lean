import NTag.NAngleCap
namespace NTag.Qutrit.Res.Coh
noncomputable section
open scoped BigOperators ComplexConjugate
theorem equality_vec {K} [Fintype K] (u v:K→ℂ) (hu:en u=1)(hv:en v=1)(h:Sq (ov u v)=1):
 ∀i,v i=star (ov u v)*u i := by
 let c:=ov u v
 have hh:=en_diff v u (star c)
 rw [hv,hu,ov_rev u v,star_star] at hh
 have hr:(star c*c).re=1:=by rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.ofReal_re];exact h
 have hc:Sq (star c)=1:=by simpa [Complex.star_def] using h
 change en (fun i=>v i-star c*u i)=1+Sq (star c)*1-2*(star c*c).re at hh
 rw [hr,hc] at hh;norm_num at hh
 intro i;apply sub_eq_zero.mp;apply Complex.normSq_eq_zero.mp;apply le_antisymm _ (Complex.normSq_nonneg _)
 exact (Finset.single_le_sum (fun j (_:j∈Finset.univ)=>Complex.normSq_nonneg (v j-star c*u j)) (Finset.mem_univ i)).trans hh.le
theorem cap_geometry {R:ℝ} {ψ φ:Matrix I3 (Fin 1) ℂ} (hp:frob ψ=1)(hf:frob φ≤1)(h:singleC R ψ φ=5/6):
 moment (theta R) (pop ψ)=0 ∧ ∑i,(pop ψ i)^2=(1:ℝ)/2 := by
 have B:=cauchy_ov (vec (rot R*ψ)) (vec φ)
 have hu:en (vec (rot R*ψ))=1:=(diag_en _ (rot_unit R) _).trans hp
 rw [hu,one_mul,en_vec] at B;change Sq (amplitude (rot R) ψ φ)≤frob φ at B
 rw [singleC,single_eval] at h
 have fl:=symbol_floor ψ φ hp
 have one:frob φ=1:=by linarith
 have ao:Sq (amplitude (rot R) ψ φ)=1:=by linarith
 have fhalf:Sq (amplitude diagD ψ φ)+off (xmat ψ φ)=1/2:=by linarith
 let c:=amplitude (rot R) ψ φ
 have eq:φ=star c • (rot R*ψ):=by ext i j : 1;exact equality_vec _ _ hu ((en_vec _).trans one) ao (i,j)
 let a:=fun i:I3=>diagPhase i * ψ i 0;let x:=fun i:I3=>φ i 0
 have ha:en a=frob ψ:=by simp [en,frob,a,map_mul,phase_unit]
 have hx:en x=frob φ:=by simp [en,frob,x]
 have hD:ov a x=amplitude diagD ψ φ:=by simp [ov,amplitude,vec,a,x,diagD,Matrix.diagonal_mul,Fintype.sum_prod_type]
 have massD:diagMass a x=∑i,Sq (xmat ψ φ i i):=by simp [diagMass,xmat_entry,a,x,map_mul,phase_unit,Complex.star_def]
 have hF:=decomposed (xmat ψ φ);rw [frob_one,hp,one,one_mul,←massD] at hF
 have sy:=sym_pair a x;rw [ha,hp,one_mul,hx,one,hD] at sy
 have az:amplitude diagD ψ φ=0:=Complex.normSq_eq_zero.mp (by
    apply le_antisymm _ (Complex.normSq_nonneg _)
    linarith [Complex.normSq_nonneg (a 0*x 1+a 1*x 0),Complex.normSq_nonneg (a 0*x 2+a 2*x 0),Complex.normSq_nonneg (a 1*x 2+a 2*x 1)])
 have cc:c≠0:=by intro g;change Sq c=1 at ao;rw [g,map_zero] at ao;norm_num at ao
 have HH:=az;rw [eq,amp_scaled,star_star] at HH
 -- The phase is held fixed before rewriting the detector, including inside its coefficient.
 have ovZ:ov (vec (rot R*ψ)) (vec (diagD*ψ))=0:=by
    have hz:= (mul_eq_zero.mp HH).resolve_left cc
    rw [ov_rev];change star (amplitude diagD ψ (rot R*ψ))=0;rw [hz,star_zero]
 have hm:diagMass a x=∑ i,(pop ψ i)^2:=by
    unfold diagMass;apply Finset.sum_congr rfl;intro i _
    change Sq (diagPhase i*ψ i 0)*Sq (φ i 0)=_
    rw [eq,Matrix.smul_apply];simp [smul_eq_mul,rot,Matrix.diagonal_mul,map_mul,phase_unit,rot_unit,pop,Complex.star_def,show Sq c=1 from ao,pow_two]
 refine ⟨by rw [←overlap_moment,ovZ,mul_zero],?_⟩
 rw [az,map_zero,zero_add] at fhalf;rw [←hm];linarith
theorem half_zero_phases (θ:ℝ) (w:I3→ℝ) (hn:∀i,0≤w i) (hs:∑i,w i=1)
 (hz:moment θ w=0) (h2:∑i,(w i)^2=1/2):Real.cos θ=0 ∨ Real.cos θ= -1 := by
 have hc:Real.cos θ≤0:=by
   have m:=moment_lower θ w hn hs;rw [hz,map_zero] at m
   have k:max (Real.cos θ) 0=0:=by nlinarith
   exact (le_max_left _ _).trans_eq k
 by_contra! h
 have hn0:Real.cos θ<0:=lt_of_le_of_ne hc h.1
 have hp:=three_positive θ hn0 h.2 w hn hs hz
 have hsn:Real.sin θ≠0:=by
    intro k
    rcases Real.sin_eq_zero_iff_cos_eq.mp k with h1|h1
    · linarith
    · exact h.2 h1
 have hv:=congrArg Complex.im hz
 have im (t:ℝ):(cis t).im=Real.sin t:=by simp [cis,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
 simp [moment,Complex.mul_im,im] at hv
 have he:w 0=w 2:=sub_eq_zero.mp ((mul_eq_zero.mp (show Real.sin θ*(w 0-w 2)=0 by linarith)).resolve_left hsn)
 rw [Fin.sum_univ_three,←he] at hs h2
 have hy:w 1<1/2:=by
    have hr:=congrArg Complex.re hz;simp [moment,Complex.mul_re,cis_re,←he] at hr
    have hh:(-1:ℝ)<Real.cos θ:=lt_of_le_of_ne (Real.neg_one_le_cos _) (Ne.symm h.2)
    nlinarith [mul_pos (show 0<1+Real.cos θ by linarith) (hp 0)]
 have H:(w 1)*(3*w 1-2)=0 :=by nlinarith [congrArg (fun u:ℝ=>u^2) hs,congrArg (fun u:ℝ=>u*w 1) hs]
 rcases mul_eq_zero.mp H with g|g <;> linarith [hp 1]
theorem symmetric_half_witness (R:ℝ) (w:I3→ℝ) (hw:∀i,0≤w i) (hs:∑i,w i=1)
 (hm:moment (theta R) w=0) (hh:∑i,(w i)^2=1/2): 5/6∈TrueScores 1 1 R := by
 let ψ:Matrix I3 (Fin 1) ℂ:=flagInput w (fun _=>0)
 let u:=rot R*ψ
 have H:pop ψ=w:=flag_pop _ _ hw
 have hp:frob ψ=1:=by change ∑i,pop ψ i=1;rw [H,hs]
 have hn:en (vec u)=1:=(diag_en _ (rot_unit R) _).trans hp
 have hu:frob u=1:=(en_vec _).symm.trans hn
 have ht:Sq (amplitude (rot R) ψ u)=1:=by change Sq (ov (vec u) (vec u))=1;rw [self_ov,hn];norm_num
 have hz:=overlap_moment R ψ;rw [H,hm] at hz
 have ho:omega≠0:=fun h=>by have t:Sq omega=1:=phase_unit 1;rw [h,map_zero] at t;norm_num at t
 have dz:amplitude diagD ψ u=0:=by change ov _ (vec u)=_;rw [ov_rev,(mul_eq_zero.mp hz).resolve_left ho,star_zero]
 have hdiag:∑i,Sq (xmat ψ u i i)=1/2:=by
   rw [←hh,←H];apply Finset.sum_congr rfl;intro i _
   simp [xmat_entry,u,rot,Matrix.diagonal_mul,pop,map_mul,rot_unit,pow_two,Complex.star_def]
 have hoff:=decomposed (xmat ψ u);rw [hdiag,frob_one,hp,hu] at hoff
 have Q:=single_val_mem R ψ u hp hu;rw [single_eval,ht,dz,map_zero,zero_add,show off (xmat ψ u)=1/2 by linarith] at Q
 convert Q using 1 <;> norm_num
theorem cap_iff (R:ℝ): (5/6:ℝ)∈TrueScores 1 1 R ↔ Real.cos (theta R)=0 ∨ Real.cos (theta R)= -1 := by
 constructor
 · intro h;obtain ⟨ψ,φ,hp,hf,G⟩:=compact_realised (0:Fin 1) R
   have e:=cap_geometry hp hf (le_antisymm (one_cap _ _ G.1) (G.2 h))
   exact half_zero_phases _ _ (pop_nonneg _) hp e.1 e.2
 · rintro (h|h)
   · apply symmetric_half_witness R outerW <;> first |norm_num [outerW,Fin.sum_univ_three,Fin.forall_fin_succ] |skip
     rw [sym_moment,h];norm_num
   · let w:I3→ℝ:=![1/2,1/2,0]
     have f:cis (theta R)= -1 := by
       apply Complex.ext
       · simp [cis_re,h]
       · have k:=cis_unit (theta R);rw [Complex.normSq_apply,cis_re,h] at k
         simp;nlinarith [sq_nonneg (cis (theta R)).im]
     apply symmetric_half_witness R w <;> norm_num [moment,w,f,Fin.sum_univ_three,Fin.forall_fin_succ]
theorem cap_phases (R:ℝ): (5/6:ℝ)∈TrueScores 1 1 R ↔
 (∃k:ℤ,Real.pi/2+k*Real.pi=theta R) ∨ (∃k:ℤ,Real.pi+k*(2*Real.pi)=theta R) := by
 rw [cap_iff,Real.cos_eq_zero_iff,Real.cos_eq_neg_one_iff]
 apply or_congr_left;constructor <;> rintro ⟨k,h⟩ <;> exact ⟨k,by linarith⟩
end
end NTag.Qutrit.Res.Coh
