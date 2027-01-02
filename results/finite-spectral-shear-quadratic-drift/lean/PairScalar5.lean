import PairGeom5
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
noncomputable section
namespace S5
def sig (s x:ℝ) := x/Real.sqrt (x^2+s^2)
theorem sig_mono {s:ℝ} (hs:s≠0) : StrictMono (sig s) := by
 apply strictMono_of_deriv_pos
 intro x
 have hr : 0<x^2+s^2 := by positivity
 have hsq := Real.sq_sqrt hr.le
 have ds:= ((hasDerivAt_id x).pow 2).add_const (s^2)
 have dq:= (hasDerivAt_id x).div (ds.sqrt hr.ne') (Real.sqrt_pos.mpr hr).ne'
 have D : HasDerivAt (sig s) (s^2/(Real.sqrt (x^2+s^2))^3) x := by
  convert dq using 1
  · rfl
  · dsimp; norm_num; field_simp [(Real.sqrt_pos.mpr hr).ne']; nlinarith
 rw [D.deriv]; positivity
theorem sig_odd (s x:ℝ):sig s (-x)= -sig s x := by simp [sig,neg_div]
theorem sig_pos {s x:ℝ} (hx:0<x) : 0<sig s x := by unfold sig; positivity
theorem sig_cont {s:ℝ} (hs:s≠0) : Continuous (sig s) := by
 unfold sig; apply continuous_id.div (by fun_prop)
 intro x; exact (Real.sqrt_pos.mpr (by positivity)).ne'
def B0 (s d x:ℝ) := sig s (x/2-d)
def B1 (s d x:ℝ) := sig s (x/p-d)
def B2 (s d x:ℝ) := sig s (x/h+d)
def station (s d x:ℝ) := B0 s d x+2*B1 s d x+2*B2 s d x
theorem pBound : 1/2<p ∧ p<1 ∧ 1<h ∧ h<2 ∧ p*h=1 ∧ p+h=Real.sqrt 5 := by
 have hs:=Real.sq_sqrt (by norm_num:(0:ℝ)≤5)
 have h2:2<Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
 have h3:Real.sqrt 5<3 := by nlinarith [Real.sqrt_nonneg 5]
 unfold h p; refine ⟨by linarith,by linarith,by linarith,by linarith,by nlinarith,by ring⟩
theorem p_pos : 0<p := by linarith [pBound.1]
theorem h_pos : 0<h := by linarith [pBound.2.2.1]
theorem station_cont {s d:ℝ} (hs:s≠0) : Continuous (station s d) := by
 have h₀ : Continuous (B0 s d) := (sig_cont hs).comp (by fun_prop : Continuous (fun x:ℝ=>x/2-d))
 have h₁ : Continuous (B1 s d) := (sig_cont hs).comp (by fun_prop : Continuous (fun x:ℝ=>x/p-d))
 have h₂ : Continuous (B2 s d) := (sig_cont hs).comp (by fun_prop : Continuous (fun x:ℝ=>x/h+d))
 exact (h₀.add (continuous_const.mul h₁)).add (continuous_const.mul h₂)
theorem Bbound {s d x:ℝ} (hs:s≠0) (hx:0≤x) : -(B2 s d x) ≤ B0 s d x := by
 unfold B2 B0; rw [←sig_odd]
 apply (sig_mono hs).monotone
 have : 0≤x/h:=div_nonneg hx h_pos.le
 linarith
theorem station_mono {s d:ℝ} (hs:s≠0) : StrictMono (station s d) := by
 intro x y e; unfold station B0 B1 B2
 have H:=sig_mono hs
 have e0 : x/2-d<y/2-d := by linarith
 have e1:=sub_lt_sub_right ((div_lt_div_iff_of_pos_right p_pos).2 e) d
 have e2 : x/h+d<y/h+d := by linarith [(div_lt_div_iff_of_pos_right h_pos).2 e]
 linarith [H e0,H e1,H e2]
theorem station_exists {s d:ℝ} (hs:s≠0) (hd:0<d) :
 ∃! x:ℝ, 0<x ∧ x<p*d ∧ station s d x=0 := by
 have e0:station s d 0<0 := by
  simp [station,B0,B1,B2,sig_odd]; linarith [sig_pos (s:=s) hd]
 have e1:0<station s d (p*d) := by
  have hb:=Bbound (s:=s) (d:=d) hs (mul_nonneg p_pos.le hd.le)
  have h2:0<B2 s d (p*d) := sig_pos (add_pos (div_pos (mul_pos p_pos hd) h_pos) hd)
  have h1:B1 s d (p*d)=0 := by unfold B1; rw [mul_div_cancel_left₀ d p_pos.ne']; simp [sig]
  unfold station; rw [h1]; linarith
 obtain ⟨x,hx,hv⟩:=intermediate_value_Icc (mul_nonneg p_pos.le hd.le) (station_cont (s:=s) (d:=d) hs).continuousOn (show 0∈Set.Icc _ _ from ⟨e0.le,e1.le⟩)
 refine ⟨x,⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_,hv⟩,?_⟩
 · rintro rfl; linarith
 · rintro rfl; linarith
 · intro y hy; exact (station_mono (d:=d) hs).injective (hy.2.2.trans hv.symm)
end S5
