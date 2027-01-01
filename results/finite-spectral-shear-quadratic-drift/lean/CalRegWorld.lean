import Cal40Lower
import CalRegistered
noncomputable section
namespace CalShear
open PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC RawSection
def Reg40 (u : ℕ→ℤ) (g T v η : ℝ) (p : ℤ) (exactDC : Bool) (Y : Full) (y : ℝ) :=
 ∃ (h : Disp) (c : Blocks→ℂ) (hc : ∀ b,‖c b‖≤1) (D : QuadLC.Drift),
 known40 D v ∧ y=2*T*(p:ℝ)*g*h.1 ∧ c=registered ∧ (exactDC=true → dcExact Y v) ∧
 ∀ (j : Fin 5) (m : Mode) (l : Band) (a : Control),
  ‖Y j m l a - actualS u (blockDevice c hc g T h) D T p j m l a‖≤η
def CanReg40 (u : ℕ→ℤ) (g T v η : ℝ) (p : ℤ) (exactDC : Bool) (r : ℝ) :=
 ∃ F : Full→ℝ, ∀ Y y, Reg40 u g T v η p exactDC Y y → Near (F Y) y r
theorem registered_prior : sourceOK registered 0 := by
 rw [← cfun_registered (fun _=>0) (by simp)]
 apply source_cfun; simp
theorem section40_registered (u : ℕ→ℤ) (g T v η δ a b d x : ℝ) (p : ℤ) (e : ℕ→ℝ)
  (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v) (hd : 0≤δ) (hz : δ=0)
  (hE : Good e (Real.arcsin (η/v)+min (Real.arcsin (η/v)) δ)) :
 Reg40 u g T v η p true (section40 u g T v η δ p (obsS u a b d x e)) x := by
 let α := Real.arcsin (η/v)
 have vp:=lt_of_le_of_lt he hlt
 have ha : 0≤α := Real.arcsin_nonneg.mpr (div_nonneg he vp.le)
 choose β hb hr using fun (j : Fin 5)=> split_budget α δ (e j) ha hd (hE j (by omega))
 let φ := fun (j : ℕ)=> if h:j<5 then -β ⟨j,h⟩ else 0
 have hφ (j : Fin 5) : φ j = -β j := dif_pos j.isLt
 let k := x/(2*T*(p:ℝ)*g)
 have hpr : (0:ℝ)<p := by exact_mod_cast hp
 have hk : 2*T*(p:ℝ)*g*k=x := by dsimp [k]; field_simp
 have corr : cfun φ=registered := by
   apply cfun_registered
   intro j hj
   let J : Fin 5:=⟨j,hj⟩
   have hbj : |β J|≤0 := by simpa only [hz,min_eq_right ha] using hb J
   have b0:=abs_nonpos_iff.mp hbj
   change φ J=0; rw [hφ,b0,neg_zero]
 refine ⟨(k,k),cfun φ,(fun i=>coeff_bound _ (by simp) _),D40 T g k v a b d,fun _ _ _ _=>rfl,hk.symm,corr,?_,?_⟩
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


theorem registered_exact_iff (u : ℕ→ℤ) (g T v η : ℝ) (p : ℤ) (exactDC : Bool) (r : ℝ)
 (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v) :
 CanReg40 u g T v η p exactDC r ↔ CanS u (Real.arcsin (η/v)) r := by
 have ha : 0≤Real.arcsin (η/v) := Real.arcsin_nonneg.mpr (div_nonneg he (he.trans hlt.le))
 have heq : Real.arcsin (η/v)+min (Real.arcsin (η/v)) 0=Real.arcsin (η/v) := by rw [min_eq_right ha,add_zero]
 constructor
 · rintro ⟨F,f⟩; refine ⟨fun z=>F (section40 u g T v η 0 p z),?_⟩
   intro a b d x e h
   obtain ⟨h',c,hc,D,gain,hy,corr,dc,n⟩:=section40_registered u g T v η 0 a b d x p e hg hT hp he hlt le_rfl rfl (heq.symm ▸ h)
   exact f _ _ ⟨h',c,hc,D,gain,hy,corr,fun _=>dc rfl,n⟩
 · intro H
   obtain ⟨F,f⟩:=(author_exact_iff u g T v η 0 p exactDC r hg hT hp he hlt le_rfl).2 (heq.symm ▸ H)
   refine ⟨F,?_⟩
   rintro Y y ⟨h,c,hc,D,gain,hy,corr,dc,n⟩
   exact f Y y ⟨h,c,hc,D,gain,hy,corr.symm ▸ registered_prior,dc,n⟩
end CalShear
