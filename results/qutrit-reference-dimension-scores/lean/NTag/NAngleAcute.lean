import NTag.NAngleEdges
namespace NTag.Qutrit.Res.Coh
noncomputable section
open scoped BigOperators ComplexConjugate
def massZ (d:I3→ℂ):ℝ:=∑i,‖d i‖
theorem box_le_one (t:ℝ) (ha:A t≤1) (hb:Bv t≤1) (d:I3→ℂ):quadratic t d≤(massZ d)^2 :=by
 have H:=form_box t d
 simp only [massZ,Fin.sum_univ_three]
 nlinarith only [H,mul_nonneg (sub_nonneg.mpr ha) (mul_nonneg (norm_nonneg (d 1)) (add_nonneg (norm_nonneg (d 0)) (norm_nonneg (d 2)))),
   mul_nonneg (sub_nonneg.mpr hb) (mul_nonneg (norm_nonneg (d 0)) (norm_nonneg (d 2)))]
theorem ab_order (t:ℝ) (h:0≤Real.cos t):A t≤Bv t := by
 have a:=adj_sq t;have b:=out_sq t
 have ab:(A t)^2≤(Bv t)^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr (Real.cos_le_one t)) (show 0≤2*Real.cos t+1 by linarith)]
 exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ab
theorem ab_mid (t:ℝ)(hc:0≤Real.cos t)(hb:1≤Bv t):2*A t≤1+Bv t :=by
 have a:=adj_sq t;have b:=out_sq t
 by_cases h:1/6≤Real.cos t
 · have H:A t≤1:= by nlinarith [norm_nonneg (adj t)]
   linarith
 · have h1:A t≤13/12:=by nlinarith [norm_nonneg (adj t)]
   have h2:7/6≤Bv t:=by
     have hh:(Real.cos t)^2≤(1/6:ℝ)^2:=by apply pow_le_pow_left₀ hc (le_of_lt (lt_of_not_ge h)) 2
     have hb0:0≤Bv t:=norm_nonneg _
     by_contra! hv
     nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hv.le)]
   linarith
theorem box_mid (t:ℝ)(hc:0≤Real.cos t)(hb:1≤Bv t)(d:I3→ℂ):
 quadratic t d≤(1+Bv t)/2*(massZ d)^2 :=by
 have H:=form_box t d;have kk:=ab_mid t hc hb
 simp only [massZ,Fin.sum_univ_three]
 nlinarith only [H,mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (‖d 0‖-‖d 2‖)),
     mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg ‖d 1‖),
     mul_nonneg (sub_nonneg.mpr kk) (mul_nonneg (norm_nonneg (d 1)) (add_nonneg (norm_nonneg (d 0)) (norm_nonneg (d 2))))]
theorem form_lift {t V:ℝ} (hk:1≤V) (H:∀d,quadratic (theta t) d≤V*(massZ d)^2) {v}
 (hv:v∈TrueScores 1 1 t):v≤V-1/3 :=by
 obtain ⟨ψ,φ,hp,hf,G⟩:=compact_realised (0:Fin 1) t
 have U:=G.2 hv
 have m:=atom_mass (ψ:=ψ) (φ:=φ); rw [hp,one_mul] at m
 change (massZ (atom ψ φ))^2≤frob φ at m
 have hh:=(H (atom ψ φ)).trans (mul_le_mul_of_nonneg_left m (by linarith : 0≤V))
 rw [one_form,hp,one_mul] at U
 nlinarith [mul_nonneg (sub_nonneg.mpr hf) (show 0≤V-1/3 by linarith)]
theorem one_flat_iff (R:ℝ): IsGreatest (TrueScores 1 1 R) (2/3) ↔ A (theta R)≤1 ∧ Bv (theta R)≤1:=by
 constructor
 · intro G
   have a:=G.2 (two_site_mem R false);have b:=G.2 (two_site_mem R true)
   norm_num at a b; constructor <;> linarith
 · rintro ⟨a,b⟩;refine ⟨one_basis R,?_⟩
   intro v hv
   have H:=form_lift (V:=1) (t:=R) le_rfl (fun d=>by simpa using box_le_one _ a b d) hv
   linarith
theorem blind_threshold (t:ℝ): A t≤1 ∧ Bv t≤1 ↔ Real.sqrt (7/12)≤Real.cos t:=by
 have a:=adj_sq t;have b:=out_sq t
 have h:=Real.sq_sqrt (by norm_num:(0:ℝ)≤7/12)
 constructor
 · rintro ⟨x,y⟩
   have hx:=mul_self_le_mul_self (norm_nonneg (adj t)) x
   have hy:=mul_self_le_mul_self (norm_nonneg (out t)) y
   change A t*A t≤_ at hx;change Bv t*Bv t≤_ at hy
   have c:0≤Real.cos t:=by nlinarith
   exact (sq_le_sq₀ (Real.sqrt_nonneg _) c).mp (by nlinarith)
 · intro ht
   have c:=mul_self_le_mul_self (Real.sqrt_nonneg _) ht
   have g:1/6≤Real.sqrt (7/12):= by nlinarith [Real.sqrt_nonneg (7/12:ℝ)]
   constructor
   · exact (sq_le_sq₀ (show 0≤A t from norm_nonneg _) zero_le_one).mp (by nlinarith)
   · exact (sq_le_sq₀ (show 0≤Bv t from norm_nonneg _) zero_le_one).mp (by nlinarith)
theorem true_one_blind (R:ℝ):IsGreatest (TrueScores 1 1 R) (2/3) ↔ Real.sqrt (7/12)≤Real.cos (theta R) :=
 (one_flat_iff R).trans (blind_threshold _)
theorem true_one_acute (R:ℝ) (hc:0≤Real.cos (theta R)):
 IsGreatest (TrueScores 1 1 R) (max (2/3) (1/6+Bv (theta R)/2)) :=by
 by_cases h:Bv (theta R)≤1
 · rw [max_eq_left (by linarith : 1/6+Bv (theta R)/2≤2/3)]
   exact (one_flat_iff _).2 ⟨(ab_order _ hc).trans h,h⟩
 · have hh:1≤Bv (theta R):=le_of_lt (lt_of_not_ge h)
   rw [max_eq_right (by linarith : 2/3≤1/6+Bv (theta R)/2)]
   refine ⟨two_site_mem R true,?_⟩
   intro v hv;have G:=form_lift (show 1≤(1+Bv (theta R))/2 by linarith) (box_mid _ hc hh) hv;linarith
theorem Bv_formula (t:ℝ): Bv t=2*Real.sqrt (4-3*Real.cos t^2)/3:=by
 have h:=out_sq t;have hin:0≤4-3*Real.cos t^2:=by nlinarith [Real.cos_sq_le_one t]
 have g:=Real.sq_sqrt hin
 apply (sq_eq_sq₀ (show 0≤Bv t from norm_nonneg _) (by positivity)).mp
 nlinarith
end
end NTag.Qutrit.Res.Coh
