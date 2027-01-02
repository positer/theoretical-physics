import PairDevice5
noncomputable section
open scoped BigOperators
open RetainedLC CalShear PhaseLC
namespace S5
theorem full_unique (A:Mask) (hc:count A=2) (z:ℂ) (x:ℝ) (H:Min3 z x) (C:Blocks→ℂ)
 (G:phaseOK A (signedGen z) C) (atMin:trDistance C=J z x 0 0/5/10) :
 ∀(i l:Bool)(r:I→ℝ), (∀j,1≤r j) → (∀j:I,sval C i l j=phaseObs A (signedGen z l) r j) →
 r=bright A x ∧ (fun k=> C (i,l,k))=midCoef A (signedGen z l) x := by
 let zz:=signedGen z
 have H'(l:Bool):Min3 (zz l) x:=by
  cases l
  · exact minConj z x H
  · exact H
 have he(l:Bool):J (zz l) x 0 0=J z x 0 0:=by
  cases l
  · exact Jconj z x 0 0
  · rfl
 have lower (i l:Bool):J z x 0 0/5≤fee (fun k=>C (i,l,k)) := by
  obtain ⟨r,hr,hy⟩:=G.2 i l; simp_rw [svalSynth] at hy;rw [←he l]
  exact (band_low A hc (zz l) x (H' _) _ r hr hy).1
 have eq : (∑i:Bool,∑l:Bool,fee (fun k=>C (i,l,k)))/40=J z x 0 0/5/10 := by
  rw [trCoef,cost_exp] at atMin;exact atMin
 simp only [Fintype.sum_bool] at eq
 have exactFee (i l:Bool):fee (fun k=>C (i,l,k))=J z x 0 0/5 := by
  cases i <;> cases l <;> linarith only [eq,lower true true,lower true false,lower false true,lower false false]
 intro i l r hr hy; simp_rw [svalSynth] at hy
 apply (band_low A hc (zz l) x (H' l) _ r hr hy).2
 rw [he,exactFee]
theorem interior_one_physical (A:Mask) (hc:count A=2) (t:ℝ) (h0:0 < |t|) (hpi:|t| < Real.pi) (b:Band) :
 ∃x:ℝ,0<x ∧ x<p*(1-(cis t).re) ∧ station (cis t).im (1-(cis t).re) x=0 ∧
 IsLeast {v:ℝ|∃C,rayOK A (cis t) C ∧ v=trDistance (insertBand b C)} (J (cis t) x 0 0/5/40) ∧
 IsLeast {v:ℝ|∃X:ℝ,0≤X ∧ v=J (cis t) X 0 0/5} (J (cis t) x 0 0/5) ∧
 (∀X:ℝ,0≤X → J (cis t) X 0 0=J (cis t) x 0 0 → X=x) := by
 obtain ⟨x,⟨hx,hu,st,H⟩,_⟩:=theta_interior _ (cis_norm _) (phase_interior h0 hpi)
 refine ⟨x,hx,hu,st,insert_min b _ _ (band_min A hc _ (cis_norm _) _ hx.le hu.le H),⟨⟨x,hx.le,rfl⟩,?_⟩,?_⟩
 · rintro v ⟨X,hX,rfl⟩;exact div_le_div_of_nonneg_right (H X 0 0 hX (by norm_num) (by norm_num)).1 (by norm_num)
 · intro X hX he;exact ((H X 0 0 hX (by norm_num) (by norm_num)).2 he).1
theorem endpoint_one_physical (A:Mask) (hc:count A=2) (b:Band) :
 IsLeast {v:ℝ|∃C,rayOK A (-1) C ∧ v=trDistance (insertBand b C)} ((1+3/Real.sqrt 5)/40) ∧
 1+3/Real.sqrt 5 < 2*Km 2 := by
 have hua:2*p ≤ p*(1-(-1:ℂ).re) := by norm_num;linarith
 have hx:0<2*p:=by linarith [p_pos]
 have eq : J (-1) (2*p) 0 0/5=1+3/Real.sqrt 5:=by rw [Jend_at,endpoint_const];ring
 refine ⟨?_,?_⟩
 · rw [←eq];exact insert_min b _ _ (band_min A hc _ (by norm_num) _ hx.le hua endpointMin)
 · have hw:=strict_gain A hc (-1) _ hx endpointMin
   rw [eq] at hw; norm_num at hw; exact hw
theorem zero_four (A:Mask) :
 IsLeast {v:ℝ|∃C,phaseOK A (signs 0) C ∧ v=trDistance C} 0 := by
 have hs (l:Bool):signs 0 l=1:=by simp [signs,cis]
 have G:phaseOK A (signs 0) registered := by
  refine ⟨registered_unit,?_⟩; intro i l; refine ⟨fun _=>1,by simp,?_⟩
  intro j; rw [registered_frames,phase_unit_obs,hs];simp [obs,step]
 refine ⟨⟨registered,G,by simp [trCoef,coefDistance]⟩,?_⟩
 rintro v ⟨C,_,rfl⟩;rw [trCoef];unfold coefDistance;positivity
theorem mask_card (A:Mask) : count A=((Finset.univ.filter (fun j:I=>active A j=1)).card:ℤ) := by
 revert A;decide +kernel
theorem Jexplicit (z:ℂ) (x:ℝ) : J z x 0 0=
 ‖(x:ℂ)+2*(z-1)‖+2*‖(x:ℂ)+(p:ℂ)*(z-1)‖+2*‖(x:ℂ)-(h:ℂ)*(z-1)‖ := by
 rw [J,sum5];norm_num [vn3,vn,L];ring
end S5
