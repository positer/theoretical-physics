import SparseDualCert
import SparsePrimalTable
import SparseThreshold
import SparseJointRead
noncomputable section
namespace Sparse
open CalShear PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC RawSection

theorem lift_row (w:Fin 5→ℤ) (z p d s e:Fin 5→ℝ) (t:Fin 5→ℤ)
 (hz:∀j,z j=p j+d j+s j+e j+(t j:ℝ)*(2*Real.pi)) :
 dot5 w z=dot5 w p+dot5 w d+dot5 w s+dot5 w e+((dot5 w t:ℤ):ℝ)*(2*Real.pi) := by
 rw [funext hz]; unfold dot5; push_cast; ring

def measure_stencil (n:Bool) (m:Fin 5) (Y:Full) := dot5 (dual n m).A (angY Y)+dot5 (dual n m).R (angR Y)

theorem joint_quotient (L:Locks) (n:Bool) (m:Fin 5) (g T v η : ℝ) (p : ℤ) (dc : Bool) (Y:Full) (y:ℝ)
 (on : ∀j,j≠m→L true true j) (hT : 0<T) (he : 0≤η) (hlt : η<v)
 (hw:World L (code n) g T v η p dc Y y) :
 let w:=dual n m
 ∃ (τ:ℝ) (k:ℤ),|τ|≤total w*Real.arcsin (η/v) ∧
 measure_stencil n m Y=slope w*y+τ+k*(2*Real.pi) := by
 obtain ⟨a,b,d,A,B,C,s,locks,E⟩:=joint_read L (code n) g T v η p dc Y y hT he hlt hw
 choose e f t q eb fb ae rf using E
 let w:=dual n m
 have ha:=lift_row w.A (angY Y) (fun j=>pol a b d j) (fun j=>enc (code n) y j) s e t ae
 have hr:=lift_row w.R (angR Y) (fun j=>pol A B C j) (fun _=>0) s f q (fun j=>by simpa only [add_zero] using rf j)
 have hzero:dot5 w.R (fun _=> (0:ℝ))=0:=by simp [dot5]
 rw [hzero] at hr
 have source:=erase_source w m s (dual_bound n m).2.1 (fun j hj=>locks j (on j hj))
 have ⟨dr,dy⟩:=dual_ann n m a b d A B C y
 change dot5 w.A _+dot5 w.R _=0 at dr
 change dot5 w.A _=slope w*y at dy
 refine ⟨dot5 w.A e+dot5 w.R f,dot5 w.A t+dot5 w.R q,?_,?_⟩
 · calc _ ≤ |dot5 w.A e|+|dot5 w.R f|:=abs_add_le (dot5 w.A e) (dot5 w.R f)
        _ ≤ _:=add_le_add (dot5_bound _ e _ eb) (dot5_bound _ f _ fb)
        _ = _:=by unfold total; ring
 · change dot5 w.A _+dot5 w.R _=slope w*y+_+(_ :ℝ)*_
   rw [ha,hr,dy]; push_cast
   linarith only [dr,source]

theorem missing_four_exact (L:Locks) (n:Bool) (m:Fin 5) (g T v η : ℝ) (p : ℤ) (dc : Bool) (r:ℝ)
 (on : ∀j,j≠m→L true true j) (off : ∀x w j,L x w j→j≠m)
 (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v)
 (small : Real.arcsin (η/v)<Real.pi/400) :
 Ach L (code n) g T v η p dc r ↔ (cert n m).y * (Real.arcsin (η/v)/(cert n m).D)≤r := by
 let α:=Real.arcsin (η/v); let w:=dual n m; let c:=cert n m
 have a0:0≤α:=Real.arcsin_nonneg.mpr (div_nonneg he (he.trans hlt.le))
 change α<Real.pi/400 at small
 have weak:α<Real.pi/60:=by linarith [Real.pi_pos]
 constructor
 · exact missing_four_lower L n m g T v η p dc r hg hT hp he hlt weak off
 · intro hr
   have crude : CanAuthor40 (code n) g T v η Real.pi p dc (amp n (2*α)) := by
     have hm:α≤Real.pi:=by linarith [Real.pi_pos]
     have rad:radius v η Real.pi=2*α:=by change α+min α Real.pi=2*α; rw [min_eq_left hm]; ring
     apply (actual_small_risk _ _ _ _ _ _ _ _ _ hg hT hp he hlt Real.pi_pos.le (by rw [rad]; cases n <;> norm_num <;> linarith)).2
     rw [rad]
   obtain ⟨coarse,H⟩:=crude
   refine ⟨fun Y=>coarse Y-pr (slope w*coarse Y-measure_stencil n m Y)/slope w,?_⟩
   intro Y y hy
   have ca : Author40 (code n) g T v η Real.pi p dc Y y:=by
     obtain ⟨h,c,hc,D,gain,eq,src,_,dc',hw⟩:=hy; exact ⟨h,c,hc,D,gain,eq,src,dc',hw⟩
   obtain ⟨τ,k,ht,hw⟩:=joint_quotient L n m g T v η p dc Y y on hT he hlt hy
   obtain ⟨pos,_,rat,short⟩:=dual_bound n m
   have hsize:slope w*amp n (2*α)+total w*α<Real.pi:=by
      have z:=mul_le_mul_of_nonneg_right short a0
      rw [show amp n (2*α)=amp n 2*α by cases n <;> simp [amp] <;> ring]
      change (slope w*amp n 2+total w)*α≤400*α at z
      linarith
   obtain ⟨k',hk'⟩:=alias_refine w.half (total w) (coarse Y) y _ τ α _ k pos ht hw (H Y y ca) hsize
   refine ⟨k',le_trans hk' ?_⟩
   change total w/slope w*α≤r
   change total w/slope w=c.y/c.D at rat
   rw [rat,show c.y/c.D*α=c.y*(α/c.D) by ring]; exact hr

/-- Evaluation for every preselected frame mask. For four frames the complement sum is a singleton. -/
def maskRisk (n:Bool) (S:Finset (Fin 5)) (α:ℝ) :=
 if S.card≤3 then amp n (2*α) else if S=Finset.univ then amp n α else
 ∑ m∈Sᶜ,(cert n m).y*(α/(cert n m).D)

theorem full_mask_table (n:Bool) (S:Finset (Fin 5)) (L:Locks) (g T v η:ℝ) (p:ℤ) (dc:Bool) (r:ℝ)
 (on : ∀j∈S,L true true j) (off : ∀x w j,L x w j→j∈S)
 (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v)
 (small : Real.arcsin (η/v)<Real.pi/400) :
 Ach L (code n) g T v η p dc r ↔ maskRisk n S (Real.arcsin (η/v))≤r := by
 have weak: Real.arcsin (η/v)<Real.pi/60:=by linarith [Real.pi_pos]
 by_cases h3:S.card≤3
 · simpa only [maskRisk,if_pos h3] using three_risk S L h3 off n g T v η p dc r hg hT hp he hlt weak
 · by_cases h5:S=Finset.univ
   · have H:=four_exact L n (fun j _=>on j (h5 ▸ Finset.mem_univ j)) g T v η p dc r hg hT hp he hlt weak
     simpa only [maskRisk,if_neg h3,if_pos h5] using H
   · have hcard:S.card=4:=by
       have h:=Finset.card_le_univ S; rw [Fintype.card_fin] at h
       by_contra hn
       have h5':S.card=5:=by omega
       exact h5 (Finset.eq_univ_of_card S (by simpa only [Fintype.card_fin] using h5'))
     have h1:Sᶜ.card=1 := by rw [Finset.card_compl,Fintype.card_fin,hcard]
     obtain ⟨m,hm⟩:=Finset.card_eq_one.mp h1
     have hmem (j:Fin 5) : j∈S ↔ j≠m:=by
       have hq:=Finset.mem_compl (s:=S) (a:=j)
       rw [hm,Finset.mem_singleton] at hq
       tauto
     have H:=missing_four_exact L n m g T v η p dc r (fun j hj=>on j ((hmem j).2 hj))
       (fun x w j hj=>(hmem j).1 (off x w j hj)) hg hT hp he hlt small
     simpa only [maskRisk,if_neg h3,if_neg h5,hm,Finset.sum_singleton] using H

#print axioms joint_quotient
#print axioms missing_four_exact
#print axioms full_mask_table
end Sparse
