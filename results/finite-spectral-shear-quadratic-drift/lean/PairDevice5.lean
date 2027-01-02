import OneBand5
noncomputable section
open scoped BigOperators
open RetainedLC CalShear PhaseLC
namespace S5
theorem Jconj (z:ℂ) (x t y:ℝ) : J (star z) x t y=J z x t y := by
 unfold J; apply Finset.sum_congr rfl;intro k _
 have he:vn3 (star z) x t y k=star (vn3 z x t y k) := by
  simp only [vn3,vn,star_add,star_mul,star_sub,star_one,Complex.star_def,Complex.conj_ofReal]
  ring
 rw [he,norm_star]
theorem minConj (z:ℂ) (x:ℝ) (H:Min3 z x) : Min3 (star z) x := by
 intro X t y hx ht hy; simpa only [Jconj] using H X t y hx ht hy
def signedGen (z:ℂ) (l:Bool) := if l then z else star z
theorem sign_id (t:ℝ):signs t=signedGen (cis t) := by
 funext l; cases l <;> simp [signs,signedGen,sgn,cstar]
theorem full_pair (A:Mask) (hc:count A=2) (z:ℂ) (hz:‖z‖=1) (x:ℝ) (hx:0≤x)
 (hu:x≤p*(1-z.re)) (H:Min3 z x) :
 IsLeast {v:ℝ|∃C,phaseOK A (signedGen z) C ∧ v=trDistance C} ((J z x 0 0/5)/10) := by
 let zz:=signedGen z
 have hz'(l:Bool):‖zz l‖=1:=by cases l <;> simp [zz,signedGen,hz]
 have hu'(l:Bool):x≤p*(1-(zz l).re):=by cases l <;> simpa [zz,signedGen,Complex.star_def] using hu
 have H'(l:Bool):Min3 (zz l) x:=by
  cases l
  · exact minConj z x H
  · exact H
 have K(l:Bool):J (zz l) x 0 0=J z x 0 0:=by
  cases l
  · exact Jconj z x 0 0
  · rfl
 let W:Blocks→ℂ:=fun q=>midCoef A (zz q.2.1) x q.2.2
 have hok:phaseOK A zz W := by
  refine ⟨fun q=>(mid_ok A hc (zz q.2.1) (hz' _) x hx (hu' _)).1 q.2.2,?_⟩
  intro i l; refine ⟨bright A x,brightGe _ _ hx,?_⟩;intro j
  rw [svalSynth];exact synthInv (phaseObs A (zz l) (bright A x)) j
 have CF (C:Blocks→ℂ) : trDistance C=(∑i:Bool,∑l:Bool,fee (fun k=>C (i,l,k)))/40 := by rw [trCoef,cost_exp];rfl
 have ew (i l:Bool):fee (fun k=>W (i,l,k))=J z x 0 0/5 := (mid_fee A hc (zz l) x).trans (by rw [K])
 have lower (C:Blocks→ℂ) (G:phaseOK A zz C) (i l:Bool): J z x 0 0/5≤fee (fun k=>C (i,l,k)) := by
  obtain ⟨r,hr,he⟩:=G.2 i l
  simp_rw [svalSynth] at he
  rw [←K l];exact (band_low A hc (zz l) x (H' _) _ r hr he).1
 constructor
 · refine ⟨W,hok,?_⟩;rw [CF];simp only [Fintype.sum_bool,ew];ring
 · rintro v ⟨C,hC,rfl⟩;rw [CF];simp only [Fintype.sum_bool]
   linarith only [lower C hC false false,lower C hC false true,lower C hC true false,lower C hC true true]
theorem unit_price (A:Mask) (hc:count A=2) (z:ℂ) : J z 0 0 0/5=‖z-1‖*Km 2 := by
 have he:=brprice A hc z 0
 have xb:bright A 0=fun _=>1:=by funext j;simp [bright]
 rw [xb,phaseUnit,priceUnit,valueKm,hc] at he;linarith
theorem strict_gain (A:Mask) (hc:count A=2) (z:ℂ) (x:ℝ) (hx:0<x) (H:Min3 z x) :
 J z x 0 0/5 < ‖z-1‖*Km 2 := by
 rw [←unit_price A hc]
 obtain ⟨le,he⟩:=H 0 0 0 (by norm_num) (by norm_num) (by norm_num)
 have ne:J z x 0 0 ≠ J z 0 0 0 := fun e=>hx.ne (he e.symm).1
 linarith only [lt_of_le_of_ne le ne]
theorem phase_interior {t:ℝ} (h0:0 < |t|) (hpi:|t| < Real.pi) : (cis t).im≠0 := by
 have hh:(cis t).im=Real.sin t:=by rw [cis_euler];simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add]
 rw [hh];rcases lt_or_gt_of_ne (abs_pos.mp h0) with ht|ht
 · exact (Real.sin_neg_of_neg_of_neg_pi_lt ht (abs_lt.mp hpi).1).ne
 · exact (Real.sin_pos_of_pos_of_lt_pi ht (abs_lt.mp hpi).2).ne'
theorem physical_pair_interior (A:Mask) (hc:count A=2) (t:ℝ) (h0:0 < |t|) (hpi:|t| < Real.pi):
 ∃! x:ℝ, 0<x ∧ x<p*(1-(cis t).re) ∧ station (cis t).im (1-(cis t).re) x=0 ∧
 Min3 (cis t) x ∧
 IsLeast {v:ℝ|∃C,phaseOK A (signs t) C ∧ v=trDistance C} (J (cis t) x 0 0/5/10) ∧
 J (cis t) x 0 0/5<‖cis t-1‖*Km 2 := by
 obtain ⟨x,⟨hx,hu,st,mn⟩,unq⟩:=theta_interior _ (cis_norm _) (phase_interior h0 hpi)
 refine ⟨x,⟨hx,hu,st,mn,?_,strict_gain A hc _ _ hx mn⟩,?_⟩
 · rw [sign_id];exact full_pair A hc _ (cis_norm _) x hx.le hu.le mn
 · intro y hy;exact unq y ⟨hy.1,hy.2.1,hy.2.2.1,hy.2.2.2.1⟩
theorem both_endpoints (A:Mask) (hc:count A=2) (t:ℝ) (ht:t=Real.pi ∨ t= -Real.pi) :
 IsLeast {v:ℝ|∃C,phaseOK A (signs t) C ∧ v=trDistance C} ((1+3/Real.sqrt 5)/10) := by
 have e : cis t=(-1:ℂ) := by rcases ht with rfl|rfl <;> rw [cis_euler] <;> simp
 rw [sign_id,e,←show J (-1) (2*p) 0 0/5=1+3/Real.sqrt 5 by rw [Jend_at,endpoint_const];ring]
 apply full_pair A hc _ (by norm_num) _ (by linarith [p_pos]) (by norm_num; linarith) endpointMin
end S5
