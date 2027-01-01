import Cal40Factor
import CalObsSection
import CalAuthorModel
noncomputable section
namespace CalShear
open PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC RawSection
open scoped BigOperators
/-- Common record independent of the hidden lift, displacement, quadratic
receiver drift, or source phase. DC is retained exactly; all other bins
(including the negative-frequency partners) obey a single closed η disk. -/
def section40 (u : ℕ→ℤ) (g T v η δ : ℝ) (p : ℤ) (z : Obs) : Full :=
 fun j m l c =>
 let w := C40 u g T v p j m l c
 let α := Real.arcsin (η/v)
 if l.val=0 then w else if c.val=(0,0) then w*(Real.cos (min α δ):ℂ)
 else w*(if l.val= -1 then z j else star (z j))*(Real.cos α:ℂ)

theorem section40_dc (u : ℕ→ℤ) (g T v η δ : ℝ) (p : ℤ) (z : Obs) :
 dcExact (section40 u g T v η δ p z) v := by
 intro j m c
 change C40 u g T v p j m 0 c.val = _
 by_cases hm : ((0,0):Mode)=m
 · subst m; simp [C40,base40,expectBase,parallel,enc,cis]
 · simp [C40,base40,expectBase,hm]

theorem section40_world (u : ℕ→ℤ) (g T v η δ a b d x : ℝ) (p : ℤ) (e : ℕ→ℝ)
  (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v) (hd : 0≤δ)
  (hE : Good e (Real.arcsin (η/v)+min (Real.arcsin (η/v)) δ)) :
 Author40 u g T v η δ p true (section40 u g T v η δ p (obsS u a b d x e)) x := by
 let α := Real.arcsin (η/v)
 have vp:=lt_of_le_of_lt he hlt
 have ha : 0≤α := Real.arcsin_nonneg.mpr (div_nonneg he vp.le)
 choose β hb hr using fun (j : Fin 5)=> split_budget α δ (e j) ha hd (hE j (by omega))
 let φ := fun (j : ℕ)=> if h:j<5 then -β ⟨j,h⟩ else 0
 have hφ (j : Fin 5) : φ j = -β j := dif_pos j.isLt
 let k := x/(2*T*(p:ℝ)*g)
 have hpr : (0:ℝ)<p := by exact_mod_cast hp
 have hk : 2*T*(p:ℝ)*g*k=x := by dsimp [k]; field_simp
 refine ⟨(k,k),cfun φ,(fun i=>coeff_bound _ (by simp) _),D40 T g k v a b d,fun _ _ _ _=>rfl,hk.symm,?_,?_,?_⟩
 · apply source_cfun; intro j; rw [hφ,abs_neg]; exact (hb j).trans (min_le_right ..)
 · intro _; exact section40_dc u g T v η δ p (obsS u a b d x e) 
 · intro j m l c
   change ‖section40 u g T v η δ p (obsS u a b d x e) j m l c -
          actualS u (whole φ g T (k,k)) (D40 T g k v a b d) T p j m l c‖≤η
   rw [whole_diag_truth _ _ _ _ _ _ _ _ _ _ _ j.isLt hT _ _ _ l.property c.property,hk,hφ]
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

theorem forty_exact_iff (u : ℕ→ℤ) (g T v η δ : ℝ) (p : ℤ) (r : ℝ)
  (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v) (hd : 0≤δ) :
 Can40 u g T v η δ p r ↔ CanS u (Real.arcsin (η/v)+min (Real.arcsin (η/v)) δ) r := by
 constructor
 · rintro ⟨F,f⟩; refine ⟨fun z=>F (section40 u g T v η δ p z),?_⟩
   intro a b d x e h; exact f _ _ (author_to_dense _ _ _ _ _ _ _ _ _ _ hT (section40_world u g T v η δ a b d x p e hg hT hp he hlt hd h))
 · rintro ⟨E,hE⟩; refine ⟨fun Y=> E (read40Pair η v δ Y),?_⟩
   intro Y y hw
   obtain ⟨a,b,d,e,good,hy⟩:=forty_full_to_obs u g T v η δ p Y y he hlt hw
   change Near (E (read40Pair η v δ Y)) y r
   rw [hy]; exact hE a b d y e good
/-- The exact manuscript block class, including optional exact DC. -/
theorem author_exact_iff (u : ℕ→ℤ) (g T v η δ : ℝ) (p : ℤ) (exactDC : Bool) (r : ℝ)
  (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v) (hd : 0≤δ) :
 CanAuthor40 u g T v η δ p exactDC r ↔ CanS u (Real.arcsin (η/v)+min (Real.arcsin (η/v)) δ) r := by
 constructor
 · rintro ⟨F,f⟩; refine ⟨fun z=>F (section40 u g T v η δ p z),?_⟩
   intro a b d x e h
   have hw:=section40_world u g T v η δ a b d x p e hg hT hp he hlt hd h
   obtain ⟨h',c,hc,D,gain,hy,prior,dc,n⟩:=hw
   exact f _ _ ⟨h',c,hc,D,gain,hy,prior,fun _=>dc rfl,n⟩
 · intro H
   obtain ⟨F,f⟩:=(forty_exact_iff u g T v η δ p r hg hT hp he hlt hd).2 H
   exact ⟨F,fun Y y hw=>f Y y (author_to_dense u g T v η δ p exactDC Y y hT hw)⟩
end CalShear
