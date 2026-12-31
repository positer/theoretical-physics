import ThreePoint
noncomputable section
open Set Filter SACQHardware SACQTwoRead SACQTwoRead.ZLocal SACQTwoRead.ZLocal.Menu SACQTwoRead.FiniteNoise
open scoped Topology
open FiniteMenuPhase.ThreePointBridge
namespace FiniteMenuPhase.ThreePoint
set_option maxHeartbeats 1000000
abbrev t₀ : ℝ := -(181/6250)
abbrev tb : ℝ := 127/1000
abbrev w : ℝ := 9/40
abbrev yw : ℝ := D w
abbrev y₀ : ℝ := e/(a+t₀)
abbrev yb : ℝ := line v tb+1/200000

theorem must_touch {ι : Type*} [Finite ι] (P : ι→Probe)
    (ok : minimax P e≤r) : ∃ i, |slope (P i) T₀|=D v := by
  by_contra! no
  have every (i:ι) : (a-T₀)*|slope (P i) T₀| < e := by
    have ub := abs_slope_le (by norm_num : (0:ℝ)≤v) (by norm_num : v≤2/5) (P i)
    change |slope (P i) (T v)|≤D v at ub; rw [constants.2.2] at ub
    have lt := ub.lt_of_ne (no i)
    have en : e=(a-T₀)*D v := by norm_num [e,a,T₀,D,v]
    rw [en]; exact mul_lt_mul_of_pos_left lt (by norm_num [a,T₀])
  have near : ∀ᶠ t in 𝓝 T₀, ∀ i, (a-t)*|slope (P i) t|<e := by
    apply Filter.eventually_all.mpr
    intro i
    have c : Continuous (fun t:ℝ => (a-t)*|slope (P i) t|) := by unfold slope; fun_prop
    exact c.continuousAt.eventually_lt continuousAt_const (every i)
  obtain ⟨δ,hδ,nh⟩ := Metric.eventually_nhds_iff.mp near
  let d := min (δ/2) (1/100)
  have dp : 0<d := lt_min (by linarith) (by norm_num)
  have du : d≤1/100 := min_le_right _ _
  have dd : d<δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let t := T₀-d
  have dnh := nh (y:=t) (by dsimp [t]; rw [Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_of_pos dp];exact dd)
  have tpos : 0<t := by dsimp [t,T₀];linarith
  have th : t<T₀ := by dsimp [t];linarith
  have hpos : 0≤a-t := by norm_num [a,T₀] at th ⊢;linarith
  have dom : a-t≤edge t := by rw [edge,abs_of_pos tpos]
  obtain ⟨il,ir⟩ := (edge_iff hpos).mpr dom
  have high : r<chord t (a-t) := by
    unfold chord
    apply (lt_div_iff₀ (mul_pos (by norm_num) (chordPosDen il ir))).mpr
    norm_num [r,a,T₀] at th ⊢; nlinarith only [th]
  exact (not_lt_of_ge ok) (true_witness P (by norm_num [e]) hpos dom (fun i => (dnh i).le) high)

theorem abs_active {p : Probe} (hit : |slope p T₀|=D v) (t : ℝ) :
    |slope p t|=|line v t| := by
  have main (σ : ℝ) (hs : σ=1 ∨ σ= -1) (h : σ*slope p (T v)=D v) : σ*slope p t=line v t := by
    have cs := contactSlope (v:=v) (by norm_num) (by norm_num) p hs h
    rw [←slopeLine _ _ (by norm_num) (by norm_num),actual_line_eq,←cs,←h]
    unfold slope;ring
  by_cases sign : 0≤slope p T₀
  · rw [abs_of_nonneg sign] at hit
    have m := main 1 (Or.inl rfl) (by rw [one_mul,constants.2.2];exact hit)
    simpa using congrArg abs m
  · rw [abs_of_neg (lt_of_not_ge sign)] at hit
    have m := main (-1) (Or.inr rfl) (by rw [neg_one_mul,constants.2.2];exact hit)
    simpa using congrArg abs m

theorem two_impossible (P : Bool→Probe) : r<minimax P e := by
  by_contra! ok
  obtain ⟨i,hit⟩ := must_touch P ok
  let q := P (!i)
  have necessary {t H y:ℝ} (hp : |line v t|≤y) (ho : 0≤H) (hy : H*y≤e)
      (he : H≤edge t) (hf : r<chord t H) : y < |slope q t| := by
    by_contra! bad
    have bound (j:Bool) : H*|slope (P j) t|≤e := by
      apply le_trans _ hy
      apply mul_le_mul_of_nonneg_left _ ho
      by_cases same : j=i
      · rw [same,abs_active hit];exact hp
      · have other : j=(!i) := by cases i <;> cases j <;> simp_all
        rw [other];exact bad
    exact (not_lt_of_ge ok) (true_witness P (by norm_num [e]) ho he bound hf)
  have first : y₀ < |slope q t₀| := by
    apply necessary (H:=a+t₀) <;> norm_num [a,v,t₀,y₀,e,r,line,K,edge,chord]
  have second : yb < |slope q tb| := by
    apply necessary (H:=e/yb) <;> norm_num [a,v,tb,yb,e,r,line,K,edge,chord]
  have zero := abs_slope_le (v:=0) (by norm_num) (by norm_num) q
  have endpt := abs_slope_le (v:=2/5) (by norm_num) (by norm_num) q
  have middle := abs_slope_le (v:=w) (by norm_num) (by norm_num) q
  obtain ⟨za,zb⟩ := abs_le.mp zero
  obtain ⟨ea,eb⟩ := abs_le.mp endpt
  obtain ⟨ma,mb⟩ := abs_le.mp middle
  rcases lt_abs.mp first with f|f <;> rcases lt_abs.mp second with s|s <;>
    norm_num [slope,T,D,t₀,tb,w,yb,y₀,e,v,line,K,a] at f s za zb ea eb ma mb <;> linarith only [f,s,za,zb,ea,eb,ma,mb]

#print axioms must_touch
#print axioms abs_active
#print axioms two_impossible
end FiniteMenuPhase.ThreePoint
