import SparseGauge
import Cal40Risk
import CalRegWorld
noncomputable section
namespace Sparse
open CalShear PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC RawSection
theorem sparse_section (S : Finset (Fin 5)) (L : Locks) (hs : S.card≤3) (hm : ∀ x w j, L x w j → j ∈ S) (u : ℕ→ℤ) (g T v η δ a b d x : ℝ) (p : ℤ) (e : ℕ→ℝ)
  (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v) (hd : 0≤δ)
  (hE : Good e (Real.arcsin (η/v)+min (Real.arcsin (η/v)) δ)) :
 World L u g T v η p true (section40 u g T v η δ p (obsS u a b d x e)) x := by
 let α := Real.arcsin (η/v)
 have vp:=lt_of_le_of_lt he hlt
 have ha : 0≤α := Real.arcsin_nonneg.mpr (div_nonneg he vp.le)
 choose β hb hr using fun (j : Fin 5)=> split_budget α δ (e j) ha hd (hE j (by omega))
 let φ := fun (j : ℕ)=> if h:j<5 then -β ⟨j,h⟩ else 0
 have hφ (j : Fin 5) : φ j = -β j := dif_pos j.isLt
 let k := x/(2*T*(p:ℝ)*g)
 have hpr : (0:ℝ)<p := by exact_mod_cast hp
 have hk : 2*T*(p:ℝ)*g*k=x := by dsimp [k]; field_simp
 obtain ⟨A,B,C,hi⟩:=interp3 S hs φ
 let ψ := fun (n:ℕ)=>φ n-pol A B C n
 refine ⟨(k,k),cfun ψ,(fun i=>coeff_bound _ (by simp) _),shift (D40 T g k v a b d) A B C,fun _ _ _ _=>rfl,hk.symm,cfun_pi _,?_,?_,?_⟩
 · intro x w j hj; refine ⟨1,le_rfl,?_⟩; rw [cfun_sval]; have hz : ψ j=0 := sub_eq_zero.mpr (hi j (hm x w j hj)).symm; simp [hz,cis]
 · intro _; exact section40_dc u g T v η δ p (obsS u a b d x e) 
 · intro j m l c
   change ‖section40 u g T v η δ p (obsS u a b d x e) j m l c -
          actualS u (whole ψ g T (k,k)) (shift (D40 T g k v a b d) A B C) T p j m l c‖≤η
   rw [shifted_truth u φ g T v k a b d A B C p j j.isLt hT _ _ _ l.property c.property,hk,hφ]
   unfold section40
   by_cases hl : l.val=0
   · simp [hl,cis,he]
   simp only [if_neg hl]
   have hbnd:=C40_bound u g T v p j m l.val hl c.val (he.trans hlt.le)
   let q := pol a b d j-enc u x j
   change ‖(if c.val=(0,0) then _ else _) -
        C40 u g T v p j m l.val c.val*cis ((l.val:ℝ)* -β j + if c.val=(0,0) then 0 else -(l.val:ℝ)*q)‖≤η
   by_cases hc : c.val=(0,0)
   · simp only [if_pos hc,add_zero]
     apply ref_window _ _ _ _ _ hbnd he hlt hd
     rcases l.property with h|h|h
     · simpa [h] using hb j
     · exact (hl h).elim
     · simpa [h] using hb j
   · simp only [if_neg hc]
     rcases l.property with h|h|h
     · have ht := active_window (C40 u g T v p j m l.val c.val) v η q (e j) (β j) hbnd he hlt (hr j)
       simpa only [h,if_true,Int.cast_neg,Int.cast_one,neg_neg,one_mul,neg_one_mul,obsS,add_comm (β j) q] using ht
     · exact (hl h).elim
     · have hres : |-e j- -β j|≤α := by rw [show -e j- -β j= -(e j-β j) by ring,abs_neg]; exact hr j
       have ht := active_window (C40 u g T v p j m l.val c.val) v η (-q) (-e j) (-β j) hbnd he hlt hres
       have ne : (1:ℤ) ≠ -1 := by decide
       simp only [h,if_neg ne,Int.cast_one,one_mul,neg_one_mul,obsS,conj_cis,neg_add_rev]
       simpa only [h,q,add_comm (-e j),add_comm (-β j)] using ht


theorem three_exact (S : Finset (Fin 5)) (L : Locks) (hs : S.card≤3) (hm : ∀ x w j, L x w j → j∈S)
 (u : ℕ→ℤ) (g T v η : ℝ) (p : ℤ) (dc : Bool) (r : ℝ)
 (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v) :
 Ach L u g T v η p dc r ↔ CanS u (2*Real.arcsin (η/v)) r := by
 let α := Real.arcsin (η/v)
 have ha : α≤Real.pi := by linarith [Real.arcsin_le_pi_div_two (η/v),Real.pi_pos]
 have id : α+min α Real.pi=2*α := by rw [min_eq_left ha]; ring
 constructor
 · rintro ⟨F,f⟩; refine ⟨fun z=>F (section40 u g T v η Real.pi p z),?_⟩
   intro a b d y e h
   obtain ⟨h',c,hc,D,gain,hy,sok,lok,hDC,n⟩:=sparse_section S L hs hm u g T v η Real.pi a b d y p e hg hT hp he hlt Real.pi_pos.le (id.symm ▸ h)
   exact f _ _ ⟨h',c,hc,D,gain,hy,sok,lok,fun _=>hDC rfl,n⟩
 · intro H
   obtain ⟨F,f⟩:=(author_exact_iff u g T v η Real.pi p dc r hg hT hp he hlt Real.pi_pos.le).2 (id.symm ▸ H)
   refine ⟨F,?_⟩
   rintro Y y ⟨h,c,hc,D,gain,hy,sok,_,dc,n⟩
   exact f Y y ⟨h,c,hc,D,gain,hy,sok,dc,n⟩
#print axioms sparse_section
#print axioms three_exact
end Sparse
