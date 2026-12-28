import ArcFour
namespace Nielsen.Witness
open Filter Topology Matrix
open scoped Matrix
noncomputable section
theorem pickPos {P:ℝ→Prop} (e:∀ᶠ t in 𝓝 (0:ℝ), P t) : ∃t:ℝ,0<t ∧ P t := by
 obtain ⟨δ,d,H⟩:=Metric.eventually_nhds_iff.mp e
 exact ⟨δ/2,by linarith,H (by rw [Real.dist_eq,sub_zero,abs_of_pos (by linarith)];linarith)⟩
theorem qstrict {r x y:ℝ} (hr:0≤r)(rx:1+r≤x)(xy:x<y):Q3 r x<Q3 r y := by
 have e1:r≤x-1 := by linarith
 have e2:r<y-1 := by linarith
 have h1:= (sq_le_sq₀ hr (hr.trans e1)).mpr e1
 have h2:= (sq_lt_sq₀ hr (hr.trans e2.le)).mpr e2
 have h3:r*r≤(x-1)*(y-1) := mul_le_mul e1 e2.le hr (hr.trans e1)
 have h4:0<(y-1)^2+(x-1)*(y-1)+(x-1)^2-3*r^2 := by nlinarith only [h1,h2,h3]
 have h5:=mul_pos (sub_pos.mpr xy) h4
 unfold Q3; nlinarith only [h5]
theorem good_regime (r:ℝ)(hr:0<r)(hu:r<1/2):∃p,Prog r p := by
 by_cases h:r≤1/4
 · exact ⟨true,hr,hu,by simpa using h⟩
 · exact ⟨false,hr,hu,by simpa using lt_of_not_ge h⟩
theorem allRadius {r:ℝ}(hr:0<r)(hu:r<1/2):
 ∃x y:ℝ, Pt r x ∧ Pt r y ∧ x<y ∧ A2 r y<A2 r x ∧ Q3 r x<Q3 r y := by
 obtain ⟨p,G⟩:=good_regime r hr hu
 have ha:∀ᶠ t:ℝ in 𝓝 0, t<r/4:=gt_mem_nhds (by linarith)
 have e:∀ᶠ t:ℝ in 𝓝 0, propAt r p t ∧ t<r/4 := (arc_eventually G).and ha
 obtain ⟨t,ht,pt,st⟩:=pickPos e
 have hY:= (arc_interior hr ht st).2.2.2
 have y0:yyArc r 0=0:=by simp [yyArc]
 have ne0:cc p r 0≠cc p r t:=by
  cases p <;> simp [cc,y0] <;> linarith
 have yc:Continuous (yyArc r):=by unfold yyArc;fun_prop
 have C:Continuous (cc p r):=by cases p <;> unfold cc <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> fun_prop
 have different:∀ᶠ v:ℝ in 𝓝 0,cc p r v≠cc p r t := by
  rcases lt_or_gt_of_ne ne0 with h|h
  · exact (C.continuousAt.tendsto.eventually_lt_const h).mono (fun _ hv=>hv.ne)
  · exact (C.continuousAt.tendsto.eventually_const_lt h).mono (fun _ hv=>hv.ne')
 obtain ⟨v,hv,⟨pv,sv⟩,nv⟩:=pickPos (e.and different)
 have PC:=physical_point G ht st pt
 have PV:=physical_point G hv sv pv
 have two:∃x y,Pt r x ∧ Pt r y ∧ x<y := by
  rcases lt_or_gt_of_ne nv with k|k
  · exact ⟨_,_,PV,PC,k⟩
  · exact ⟨_,_,PC,PV,k⟩
 obtain ⟨x,y,px,py,hxy⟩:=two
 have px' := px
 have py' := py
 obtain ⟨_,_,_,_,_,_,_,_,_,rx,cx,_⟩:=px'
 obtain ⟨_,_,_,_,_,_,_,_,_,_,cy,_⟩:=py'
 refine ⟨x,y,px,py,hxy,?_,qstrict hr.le rx hxy⟩
 have h:=mul_pos (sub_pos.mpr hxy) (show 0<3-x-y by linarith)
 unfold A2;nlinarith only [h]
#print axioms pickPos
#print axioms qstrict
#print axioms good_regime
#print axioms allRadius
end
end Nielsen.Witness
