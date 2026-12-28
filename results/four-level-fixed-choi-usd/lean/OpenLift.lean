import Lift

namespace Nielsen.Witness
open Filter Topology Matrix
open scoped Matrix
noncomputable section
abbrev Realized (a b c : ℂ) :=
 ∃ A B C:Gate4, Aᴴ*A=1 ∧ Bᴴ*B=1 ∧ Cᴴ*C=1 ∧
  (∑ i, star (choi4 A i)*choi4 B i)=a ∧ (∑ i, star (choi4 B i)*choi4 C i)=b ∧
  (∑ i, star (choi4 C i)*choi4 A i)=c

theorem good_eventually {ι : Type*} {l : Filter ι} {f g h : ι → ℝ} {a b c : ℝ}
 (hf:Tendsto f l (𝓝 a)) (hg:Tendsto g l (𝓝 b)) (hh:Tendsto h l (𝓝 c))
 (H:Good a b c) : ∀ᶠ i in l, Good (f i) (g i) (h i) := by
 have u:Tendsto (fun i=>1-(f i)^2) l (𝓝 (1-a^2)) := tendsto_const_nhds.sub (hf.pow 2)
 have v:Tendsto (fun i=>disc (f i) (g i) (h i)) l (𝓝 (disc a b c)) := by
  unfold disc
  exact ((((tendsto_const_nhds.add (((tendsto_const_nhds.mul hf).mul hg).mul hh)).sub
    (hf.pow 2)).sub (hg.pow 2)).sub (hh.pow 2))
 exact (u.eventually_const_lt H.1).and (v.eventually_const_lt H.2)

noncomputable def xx (u:ℝ):ℝ:=Real.sqrt (1-u^2)
noncomputable def yy (u:ℝ):ℝ:=1-2*u^2
noncomputable def ph (u:ℝ):ℂ:=⟨xx u,u⟩
theorem dcx:ContinuousAt xx 0 := by unfold xx;fun_prop
theorem dcy:ContinuousAt yy 0 := by unfold yy;fun_prop
@[simp] theorem xx0:xx 0=1:=by norm_num [xx]
@[simp] theorem yy0:yy 0=1:=by norm_num [yy]

theorem small_choice {a b c:ℝ}(H:Good a b c):
 ∃ u:ℝ,0<u ∧ u<1/4 ∧ Good (a/xx u) (b/yy u) (c/xx u) := by
 have hf:Tendsto (fun u=>a/xx u) (𝓝 0) (𝓝 a) := by
  have t := (tendsto_const_nhds (x:=a)).div dcx.tendsto (by simp)
  change Tendsto (fun u:ℝ=>a/xx u) (𝓝 0) (𝓝 (a/xx 0)) at t
  simpa only [xx0,div_one] using t
 have hg:Tendsto (fun u=>b/yy u) (𝓝 0) (𝓝 b) := by
  have t := (tendsto_const_nhds (x:=b)).div dcy.tendsto (by simp)
  change Tendsto (fun u:ℝ=>b/yy u) (𝓝 0) (𝓝 (b/yy 0)) at t
  simpa only [yy0,div_one] using t
 have hh:Tendsto (fun u=>c/xx u) (𝓝 0) (𝓝 c) := by
  have t := (tendsto_const_nhds (x:=c)).div dcx.tendsto (by simp)
  change Tendsto (fun u:ℝ=>c/xx u) (𝓝 0) (𝓝 (c/xx 0)) at t
  simpa only [xx0,div_one] using t
 have ev:= good_eventually hf hg hh H
 have ev':∀ᶠ u:ℝ in 𝓝 0, u<1/4 ∧ Good (a/xx u) (b/yy u) (c/xx u) :=
  (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)).and ev
 obtain ⟨δ,hδ,h⟩:=Metric.eventually_nhds_iff.mp ev'
 exact ⟨δ/2,by linarith,h (by rw [Real.dist_eq,sub_zero,abs_of_pos (by linarith)];linarith)⟩

theorem phase_checks {u:ℝ} (hu:0<u) (hq:u<1/4) :
 star (ph u)*ph u=1 ∧ notAxis (ph u) ∧
 (star (ph u)*star (ph u)).re=yy u ∧ notAxis (star (ph u)*star (ph u)) := by
 have hsq: u^2<1/16 := by nlinarith [mul_pos (show 0<1/4-u by linarith) (show 0<1/4+u by linarith)]
 have hx:0<xx u:=Real.sqrt_pos.2 (by linarith)
 have he:(xx u)^2=1-u^2:=Real.sq_sqrt (by linarith)
 have hyy:0<yy u:=by unfold yy;linarith
 have hr:(star (ph u)*star (ph u)).re=yy u:=by
  simp [ph,Complex.star_def,Complex.mul_re,yy];nlinarith
 refine ⟨?_,⟨hx.ne',hu.ne'⟩,hr,⟨hr ▸ hyy.ne',?_⟩⟩
 · apply Complex.ext <;> simp [ph,Complex.star_def,Complex.mul_re,Complex.mul_im] <;> nlinarith
 · simp [ph,Complex.star_def,Complex.mul_im]; nlinarith [mul_pos hu hx]

theorem lift_local {ι:Type*} {l:Filter ι} {a b c:ℝ} (base:Good a b c) (A B C:ι→ℂ)
 (ha:Tendsto (fun i=>(A i).re) l (𝓝 a)) (ia:Tendsto (fun i=>(A i).im) l (𝓝 0))
 (hb:Tendsto (fun i=>(B i).re) l (𝓝 b)) (ib:Tendsto (fun i=>(B i).im) l (𝓝 0))
 (hc:Tendsto (fun i=>(C i).re) l (𝓝 c)) (ic:Tendsto (fun i=>(C i).im) l (𝓝 0)):
 ∀ᶠ i in l, Realized (A i) (B i) (C i) := by
 obtain ⟨u,hu,hq,HG⟩:=small_choice base
 let q:=ph u
 let w:=star q*star q
 obtain ⟨hq1,hax,hwre,haw⟩:=phase_checks hu hq
 have G:Good (a/q.re) (b/w.re) (c/q.re) := by
  change Good (a/xx u) (b/(star (ph u)*star (ph u)).re) (c/xx u)
  rw [hwre];exact HG
 have mp (v:ℂ)(F:ι→ℂ)(x:ℝ)(f:Tendsto (fun i=>(F i).re) l (𝓝 x))
    (g:Tendsto (fun i=>(F i).im) l (𝓝 0)):
    Tendsto (fun i=>mPlus v (F i)) l (𝓝 (x/v.re)) := by
  simpa [mPlus] using (f.div_const v.re).add (g.div_const v.im)
 have mm (v:ℂ)(F:ι→ℂ)(x:ℝ)(f:Tendsto (fun i=>(F i).re) l (𝓝 x))
    (g:Tendsto (fun i=>(F i).im) l (𝓝 0)):
    Tendsto (fun i=>mMinus v (F i)) l (𝓝 (x/v.re)) := by
  simpa [mMinus] using (f.div_const v.re).sub (g.div_const v.im)
 have P:=good_eventually (mp q A a ha ia) (mp w B b hb ib) (mp q C c hc ic) G
 have M:=good_eventually (mm q A a ha ia) (mm w B b hb ib) (mm q C c hc ic) G
 apply (P.and M).mono
 rintro i ⟨hp,hm⟩
 apply lifted 1 q (star q)
 · simp
 · exact hq1
 · simpa [mul_comm] using hq1
 · simpa using hax
 · exact haw
 · simpa using hax
 · simpa [w] using hp
 · simpa [w] using hm

#print axioms good_eventually
#print axioms dcx
#print axioms dcy
#print axioms xx0
#print axioms yy0
#print axioms small_choice
#print axioms phase_checks
#print axioms lift_local
end
end Nielsen.Witness
