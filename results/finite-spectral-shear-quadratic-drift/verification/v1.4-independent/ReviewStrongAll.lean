import SparseAllMasks
noncomputable section
namespace ColdStrong
open CalShear PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC RawSection Sparse
abbrev Mask := Finset (Fin 5)
def StrongWorld (S : Mask) (u : ℕ→ℤ) (g T v η : ℝ) (p : ℤ) (dc : Bool) (Y : Full) (y : ℝ) :=
 ∃ (h : Disp) (c : Blocks→ℂ) (hc : ∀ b,‖c b‖≤1) (D : QuadLC.Drift),
 known40 D v ∧ y=2*T*(p:ℝ)*g*h.1 ∧ sourceOK c Real.pi ∧
 (∀ x w (j : Fin 5), j∈S → sval c x w j=1) ∧ (dc=true → dcExact Y v) ∧
 ∀ (j : Fin 5) (m : Mode) (l : Band) (a : Control),
  ‖Y j m l a - actualS u (blockDevice c hc g T h) D T p j m l a‖≤η
def StrongAch (S : Mask) (u : ℕ→ℤ) (g T v η : ℝ) (p : ℤ) (dc : Bool) (r : ℝ) :=
 ∃ F : Full→ℝ, ∀ Y y, StrongWorld S u g T v η p dc Y y → Near (F Y) y r
theorem strong_weak (S : Mask) (u : ℕ→ℤ) (g T v η : ℝ) (p : ℤ) (dc : Bool) (r : ℝ) :
 Ach (one S) u g T v η p dc r → StrongAch S u g T v η p dc r := by
 rintro ⟨F,hF⟩; refine ⟨F,?_⟩
 rintro Y y ⟨h,c,hc,D,gain,hy,vis,h1,hd,hn⟩
 exact hF Y y ⟨h,c,hc,D,gain,hy,vis,fun x w j hj=>⟨1,le_rfl,by simpa using h1 x w j hj.2.2⟩,hd,hn⟩
theorem registered_strong (S : Mask) (u : ℕ→ℤ) (g T v η : ℝ) (p : ℤ) (dc : Bool) (Y : Full) (y : ℝ) :
 Reg40 u g T v η p dc Y y → StrongWorld S u g T v η p dc Y y := by
 rintro ⟨h,c,hc,D,gain,hy,reg,hd,hn⟩
 refine ⟨h,c,hc,D,gain,hy,by rw [reg,←cfun_registered (fun _=>0) (by simp)]; exact cfun_pi _,?_,hd,hn⟩
 intro x w j _; rw [reg,←cfun_registered (fun _=>0) (by simp),cfun_sval]; simp [cis]
theorem strong_section (S : Finset (Fin 5)) (hs : S.card≤3) (u : ℕ→ℤ) (g T v η δ a b d x : ℝ) (p : ℤ) (e : ℕ→ℝ)
  (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v) (hd : 0≤δ)
  (hE : Good e (Real.arcsin (η/v)+min (Real.arcsin (η/v)) δ)) :
 StrongWorld S u g T v η p true (section40 u g T v η δ p (obsS u a b d x e)) x := by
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
 · intro x w j hj; rw [cfun_sval]; have hz : ψ j=0 := sub_eq_zero.mpr (hi j hj).symm; simp [hz,cis]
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



theorem three_strong (S : Mask) (hs : S.card≤3) (u : ℕ→ℤ) (g T v η : ℝ)
 (p : ℤ) (dc : Bool) (r : ℝ) (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v) :
 StrongAch S u g T v η p dc r ↔ CanS u (2*Real.arcsin (η/v)) r := by
 constructor
 · rintro ⟨F,f⟩; refine ⟨fun z=>F (section40 u g T v η Real.pi p z),?_⟩
   intro a b d y e h
   have ha : Real.arcsin (η/v) ≤ Real.pi :=
      by linarith [Real.arcsin_le_pi_div_two (η/v),Real.pi_pos]
   have id : Real.arcsin (η/v)+min (Real.arcsin (η/v)) Real.pi = 2*Real.arcsin (η/v) :=
      by rw [min_eq_left ha]; ring
   obtain ⟨h',c,hc,D,gain,hy,sok,lok,hDC,n⟩:=strong_section S hs u g T v η Real.pi a b d y p e hg hT hp he hlt Real.pi_pos.le (id.symm ▸ h)
   exact f _ _ ⟨h',c,hc,D,gain,hy,sok,lok,fun _=>hDC rfl,n⟩
 · intro h; apply strong_weak
   exact (three_exact S (one S) hs (fun _ _ _ h=>h.2.2) u g T v η p dc r hg hT hp he hlt).2 h
theorem four_strong (n : Bool) (g T v η : ℝ) (p : ℤ) (dc : Bool) (r : ℝ)
 (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v)
 (small : Real.arcsin (η/v)<Real.pi/60) :
 StrongAch (mask n) (code n) g T v η p dc r ↔ amp n (Real.arcsin (η/v))≤r := by
 constructor
 · rintro ⟨F,f⟩
   have H : CanReg40 (code n) g T v η p dc r := ⟨F,fun Y y h => f Y y (registered_strong _ _ _ _ _ _ _ _ _ _ h)⟩
   have hh := (registered_exact_iff _ _ _ _ _ _ _ _ hg hT hp he hlt).1 H
   have ha : 0≤Real.arcsin (η/v) := Real.arcsin_nonneg.mpr (div_nonneg he (he.trans hlt.le))
   have hs : (if n then 30 else 18)*Real.arcsin (η/v)<Real.pi := by cases n <;> norm_num <;> linarith
   exact (exact_small n _ r ha hs).1 ((same_codes ..).1 hh)
 · intro h; apply strong_weak
   exact (four_exact (one (mask n)) n (fun _ h=>⟨rfl,rfl,h⟩) g T v η p dc r hg hT hp he hlt small).2 h
theorem strong_physical (S : Mask) (u : ℕ→ℤ) (g T v η x a b d A B C : ℝ)
 (p : ℤ) (s : ℕ→ℝ) (dc : Bool) (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v)
 (lock : ∀ (j:Fin 5), j∈S → s j=0)
 (act : ∀ j:Fin 5, |s j + pol a b d j + enc u x j|≤Real.arcsin (η/v))
 (ref : ∀ j:Fin 5, |s j + pol A B C j|≤Real.arcsin (η/v)) :
 StrongWorld S u g T v η p dc (midY u g T v η p) x := by
 let φ := fun (n:ℕ)=>s n+pol A B C n
 let ψ := fun (n:ℕ)=>φ n-pol A B C n
 have eqψ (n:ℕ) : ψ n=s n := by dsimp [ψ,φ]; ring
 let k := x/(2*T*(p:ℝ)*g)
 have hpr : (0:ℝ)<p := by exact_mod_cast hp
 have hk : 2*T*(p:ℝ)*g*k=x := by dsimp [k]; field_simp
 refine ⟨(k,k),cfun ψ,(fun i=>coeff_bound _ (by simp) _),shift (D40 T g k v (A-a) (B-b) (C-d)) A B C,fun _ _ _ _=>rfl,hk.symm,cfun_pi _,?_,fun _=>midDC u g T v η p,?_⟩
 · intro x w j hj; rw [cfun_sval,eqψ,lock _ hj]; simp [cis]
 · intro j m l c
   change ‖midY u g T v η p j m l c-actualS u (whole ψ g T (k,k)) (shift (D40 T g k v (A-a) (B-b) (C-d)) A B C) T p j m l c‖≤η
   rw [shifted_truth u φ g T v k (A-a) (B-b) (C-d) A B C p j j.isLt hT _ _ _ l.property c.property,hk]
   unfold midY
   by_cases hl : l.val=0
   · simp [hl,cis,he]
   rw [if_neg hl]
   have α0:=Real.arcsin_nonneg.mpr (div_nonneg he (he.trans hlt.le))
   let θ := (l.val:ℝ)*φ j + (if c.val=(0,0) then 0 else -(l.val:ℝ)*(pol (A-a) (B-b) (C-d) j - enc u x j))
   have go (h : |θ|≤Real.arcsin (η/v)) : ‖C40 u g T v p j m l.val c.val*(Real.cos (Real.arcsin (η/v)):ℂ) - C40 u g T v p j m l.val c.val*cis θ‖≤η := by
     simpa only [min_self] using ref_window (C40 u g T v p j m l.val c.val) v η (Real.arcsin (η/v)) θ
       (C40_bound _ _ _ _ _ _ _ _ hl _ (he.trans hlt.le)) he hlt α0 (by simpa only [min_self] using h)
   apply go
   dsimp only [θ]
   rcases l.property with el|el|el
   · by_cases z:c.val=(0,0)
     · simp only [el,z,ite_true,add_zero,Int.cast_neg,Int.cast_one,neg_one_mul,abs_neg]; exact ref j
     · simp only [el,Int.cast_neg,Int.cast_one,neg_neg,one_mul,neg_one_mul,if_neg z]
       convert (show |-(s j + pol a b d j + enc u x j)|≤Real.arcsin (η/v) by simpa only [abs_neg] using act j) using 2 <;> dsimp [φ,pol] <;> ring
   · exact (hl el).elim
   · by_cases z:c.val=(0,0)
     · simpa [el,z,φ] using ref j
     · simp only [el,Int.cast_one,one_mul,neg_one_mul,if_neg z]
       convert act j using 2 <;> dsimp [φ,pol] <;> ring

/-- The sign-flipped witness reuses exactly the same complex array. -/
theorem strong_primal (S : Mask) (u : ℕ→ℤ) (g T v η y a b d A B C : ℝ)
 (p : ℤ) (s : ℕ→ℝ) (dc : Bool) (r : ℝ) (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v)
 (lock : ∀ (j:Fin 5), j∈S → s j=0)
 (act : ∀ j:Fin 5, |s j + pol a b d j + enc u y j|≤Real.arcsin (η/v))
 (ref : ∀ j:Fin 5, |s j + pol A B C j|≤Real.arcsin (η/v)) (short : 4*y≤Real.pi)
 (H : StrongAch S u g T v η p dc r) : y≤r := by
 obtain ⟨F,f⟩:=H
 have plus:=f _ _ (strong_physical S u g T v η y a b d A B C p s dc hg hT hp he hlt lock act ref)
 have minus:=f _ _ (strong_physical S u g T v η (-y) (-a) (-b) (-d) (-A) (-B) (-C) p (fun j=> -s j) dc hg hT hp he hlt
    (fun j hj=>by simp [lock j hj])
    (fun j=>by convert (show |-(s j+pol a b d j+enc u y j)|≤Real.arcsin (η/v) by simpa only [abs_neg] using act j) using 2 <;> unfold pol enc <;> ring)
    (fun j=>by convert (show |-(s j+pol A B C j)|≤Real.arcsin (η/v) by simpa only [abs_neg] using ref j) using 2 <;> unfold pol <;> ring))
 obtain ⟨k,h⟩:=balls_meet minus plus
 have hh:=lattice_lower (d:=y- -y) (s:=2*y) (by linarith) (by linarith) k
 linarith
theorem strong_missing_lower (S : Mask) (n : Bool) (m : Fin 5) (g T v η : ℝ) (p : ℤ) (dc : Bool)
 (r:ℝ) (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v)
 (small : Real.arcsin (η/v)<Real.pi/60)
 (hm : ∀j∈S,j≠m) (feas : StrongAch S (code n) g T v η p dc r) :
 (cert n m).y * (Real.arcsin (η/v)/(cert n m).D)≤r := by
 let c:=cert n m
 let α:=Real.arcsin (η/v)
 let scale:=α/c.D
 obtain ⟨cD,cy,cb⟩:=cert_feasible n m
 have a0 : 0≤α:=Real.arcsin_nonneg.mpr (div_nonneg he (he.trans hlt.le))
 have cD' : 0<c.D:=cD
 have non : 0≤scale:=div_nonneg a0 cD'.le
 have Dscale : c.D*scale=α:=by dsimp [scale]; field_simp
 change c.y*scale≤r
 apply strong_primal S (code n) g T v η (c.y*scale) (c.a*scale) (c.b*scale) (c.c*scale) (c.A*scale) (c.B*scale) (c.C*scale) p (fun j=>spike m c.s j * scale) dc r hg hT hp he hlt
 · intro j hj; simp [spike,Fin.val_ne_of_ne (hm j hj)]
 · intro j
   rw [show _ + pol (c.a*scale) (c.b*scale) (c.c*scale) j + enc (code n) (c.y*scale) j =
      (spike m c.s j + pol c.a c.b c.c j + enc (code n) c.y j)*scale by dsimp [pol,enc]; ring,abs_mul,abs_of_nonneg non]
   exact (mul_le_mul_of_nonneg_right (cb j).1 non).trans_eq Dscale
 · intro j
   rw [show _ + pol (c.A*scale) (c.B*scale) (c.C*scale) j =
      (spike m c.s j + pol c.A c.B c.C j)*scale by dsimp [pol]; ring,abs_mul,abs_of_nonneg non]
   exact (mul_le_mul_of_nonneg_right (cb j).2 non).trans_eq Dscale
 · have hh:=mul_le_mul_of_nonneg_right (show 4*c.y≤60*c.D from cy) non
   rw [mul_assoc 60,Dscale] at hh
   change α<Real.pi/60 at small
   linarith
 · exact feas

theorem all_strong (n : Bool) (S : Mask) (g T v η : ℝ) (p : ℤ) (dc : Bool) (r : ℝ)
 (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v)
 (small : Real.arcsin (η/v)<Real.pi/400) :
 StrongAch S (code n) g T v η p dc r ↔ maskRisk n S (Real.arcsin (η/v))≤r := by
 let α := Real.arcsin (η/v)
 have hs : α<Real.pi/60 := by dsimp [α]; linarith [Real.pi_pos]
 have ha : 0≤α := Real.arcsin_nonneg.mpr (div_nonneg he (he.trans hlt.le))
 have th:= full_mask_table n S (one S) g T v η p dc r (fun _ hj=>⟨rfl,rfl,hj⟩) (fun _ _ _ h=>h.2.2) hg hT hp he hlt small
 constructor
 · intro h
   by_cases h3:S.card≤3
   · have hcan := (three_strong S h3 (code n) g T v η p dc r hg hT hp he hlt).1 h
     have hweak := (three_exact S (one S) h3 (fun _ _ _ h=>h.2.2) (code n) g T v η p dc r hg hT hp he hlt).2 hcan
     exact th.1 hweak
   · by_cases h5:S=Finset.univ
     · obtain ⟨F,f⟩:=h
       have H : CanReg40 (code n) g T v η p dc r := ⟨F,fun Y y h=>f Y y (registered_strong _ _ _ _ _ _ _ _ _ _ h)⟩
       have hh := (registered_exact_iff _ _ _ _ _ _ _ _ hg hT hp he hlt).1 H
       have hs' : (if n then 30 else 18)*α<Real.pi := by cases n <;> norm_num <;> linarith
       simpa only [maskRisk,if_neg h3,if_pos h5] using (exact_small n α r ha hs').1 ((same_codes ..).1 hh)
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
       simpa only [maskRisk,if_neg h3,if_neg h5,hm,Finset.sum_singleton] using
        strong_missing_lower S n m g T v η p dc r hg hT hp he hlt hs (fun j hj=>(hmem j).1 hj) h
 · intro h; exact strong_weak _ _ _ _ _ _ _ _ _ (th.2 h)
#print axioms strong_weak
#print axioms registered_strong
#print axioms strong_section
#print axioms three_strong
#print axioms four_strong
#print axioms strong_physical
#print axioms strong_primal
#print axioms strong_missing_lower
#print axioms all_strong
end ColdStrong
