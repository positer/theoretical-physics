import CalShearBase
noncomputable section
namespace CalShear
open PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC RawSection
open scoped BigOperators
/-- Absolute gain 12v is known on all channels (including the known DC). -/
def knownGain (D : QuadLC.Drift) (v : ℝ) := ∀ j m l c, D.g j m l c=(12*v:ℝ)
def feasible (s : ℕ→ℤ) (g T v η : ℝ) (p : ℤ) (Y : Full) (y : ℝ) :=
  ∃ (h : Disp) (D : QuadLC.Drift), knownGain D v ∧ y=2*T*(p:ℝ)*g*h.1 ∧
   ∀ (j : Fin 5) (m : Mode) (l : Band) (c : Control),
    ‖Y j m l c - actualS s (dev g h) D T p j m l c‖≤η
def achievable (s : ℕ→ℤ) (g T v η : ℝ) (p : ℤ) (r : ℝ) :=
  ∃ F : Full→ℝ, ∀ Y y, feasible s g T v η p Y y → Near (F Y) y r
def mn : Band := ⟨-1,Or.inl rfl⟩
def c1 : Control := ⟨e1,Or.inr (Or.inl rfl)⟩
def direct (Y : Full) : Obs := fun j => unit (Y j e2 mn c1)

theorem known_reduction (s : ℕ→ℤ) (g T v η : ℝ) (p : ℤ) (Y : Full) (y : ℝ)
  (he : 0≤η) (hlt : η<v) (hw : feasible s g T v η p Y y) :
  ∃ a b d e, Good e (Real.arcsin (η/v)) ∧ direct Y=obsS s a b d y e := by
  obtain ⟨h,D,hD,rfl,hY⟩ := hw
  obtain ⟨a,b,d,rwT⟩ := direct_exact s g T v p h D hD
  have hv := lt_of_le_of_lt he hlt
  have aux (j : Fin 5) : ∃ θ : ℝ, |θ| ≤ Real.arcsin (η/v) ∧
   direct Y j = cis (pol a b d j - enc s (2*T*(p:ℝ)*g*h.1) j+θ) := by
    let t := pol a b d j - enc s (2*T*(p:ℝ)*g*h.1) j
    have hz : v ≤ ‖(v:ℂ)*cis t‖ := by simp [norm_mul,Real.norm_eq_abs,abs_of_pos hv]
    have hnoise := hY j e2 mn c1
    change ‖Y j e2 mn c1 - actualS s (dev g h) D T p j e2 (-1) e1‖≤η at hnoise
    rw [rwT] at hnoise
    obtain ⟨r,θ,hr,hθ,hq⟩ := relative_polar ((v:ℂ)*cis t) (Y j e2 mn c1) v η he hlt hz hnoise
    refine ⟨θ,hθ,?_⟩
    change unit (Y j e2 mn c1) = cis (t+θ)
    rw [hq]; simp only [unit_mul,unit_pos _ hv,unit_pos _ hr,unit_cis,one_mul,mul_one,cis_add]
  choose θ hθ eqθ using aux
  let f : ℕ→ℝ := fun j => if h5 : j<5 then θ ⟨j,h5⟩ else 0
  refine ⟨a,b,d,f,?_,?_⟩
  · intro j h4; simpa [f,show j<5 by omega] using hθ ⟨j,by omega⟩
  · funext j; simpa [obsS,f,j.isLt] using eqθ j

/-- Choice of origins for the true diagonal shear h=(k,k). The absolute gain
does not change with the state, shear, hardware, frequency or noise. -/
def drift (T g k v a b d : ℝ) : QuadLC.Drift where
 o _ := (0,0)
 v _ := (0,0)
 acc _ := (0,0)
 α c := if c=(0,0) then 0 else a
 ω c := T*g*k+(if c=(0,0) then 0 else b)
 β c := if c=(0,0) then 0 else d
 g _ _ _ _ := (12*v:ℝ)

def C (u : ℕ→ℤ) (g T v : ℝ) (p : ℤ) (j : ℕ) (m : Mode) (l : ℤ) (c : Mode) : ℂ :=
  expectBase ((j:ℝ)*T*g) m l * (12*v:ℝ) * cis (-enc u (2*T*(p:ℝ)*g*parallel m c) j)

theorem diag_truth (u : ℕ→ℤ) (g T v k a b d : ℝ) (p : ℤ) (j : ℕ) (m c : Mode)
  (l : ℤ) (hl : line l) (hc : hardware c) :
  actualS u (dev g (k,k)) (drift T g k v a b d) T p j m l c =
   C u g T v p j m l c * cis (if c=(0,0) then 0 else
      -(l:ℝ)*(pol a b d j-enc u (2*T*(p:ℝ)*g*k) j)) := by
  rw [actualS,QuadLC.physical_factor (dev g (k,k)) (drift T g k v a b d) T (sign j*u j*p) j m l c (by change (0:ℕ)<3; decide) (star_narrow _ hl),
    diag_base _ _ _ _ _ _ hl, hrow, origin_polynomial]
  unfold C
  change _ * cis _ * (12*v:ℝ) * cis _ = _
  rw [show ∀ (x y z : ℂ), x*y*(12*v:ℝ)*z=(x*(12*v:ℝ))*(y*z) by intros; ring]
  simp only [mul_assoc,←cis_add]
  congr 3
  rcases hc with rfl |rfl |rfl <;>
    rcases (show sign j=1 ∨ sign j= -1 by unfold sign; split <;> simp) with hs|hs <;>
    simp [hs,drift,originPhase,dotDisp,pol,enc,e1,e2] <;> ring

/-- Unit axis carrier, times at most the bright amplitude v, on each nonzero
angular line. The larger known DC value needs no such bound. -/
theorem C_bound (u : ℕ→ℤ) (g T v : ℝ) (p : ℤ) (j : ℕ) (m : Mode)
  (l : ℤ) (hl : l≠0) (c : Mode) (hv : 0≤v) :
  ‖C u g T v p j m l c‖ ≤ v := by
  simp only [C,norm_mul,cis_norm,mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (show 0≤12*v by positivity), expectBase,if_neg hl]
  by_cases h1 : ((1,0):Mode)=m
  · subst m; norm_num [norm_mul,abs_of_nonneg hv] <;> linarith
  by_cases h2 : ((0,1):Mode)=m
  · subst m; norm_num [norm_mul,abs_of_nonneg hv] <;> linarith
  by_cases h3 : ((-1,0):Mode)=m
  · subst m; norm_num [norm_mul,abs_of_nonneg hv] <;> linarith
  by_cases h4 : ((0,-1):Mode)=m
  · subst m; norm_num [norm_mul,abs_of_nonneg hv] <;> linarith
  simpa [h1,h2,h3,h4]

theorem conj_cis (x : ℝ) : star (cis x) = cis (-x) := by
  rw [cis_euler,cis_euler,Real.cos_neg,Real.sin_neg]
  simp only [star_add,star_mul,Complex.star_def,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  ring

def sectionObs (u : ℕ→ℤ) (g T v η : ℝ) (p : ℤ) (z : Obs) : Full :=
 fun j m l c =>
 let w := C u g T v p j m l c
 if c.val=(0,0) ∨ l.val=0 then w else
 w * (if l.val=(-1:ℤ) then z j else star (z j)) * (Real.cos (Real.arcsin (η/v)):ℂ)

theorem arc_small (w : ℂ) (v η t q : ℝ) (hv : ‖w‖≤v)
  (he : 0≤η) (hlt : η<v) (ht : |t|≤Real.arcsin (η/v)) :
  ‖w*cis (q+t)*(Real.cos (Real.arcsin (η/v)):ℂ)-w*cis q‖≤η := by
  have vp := lt_of_le_of_lt he hlt
  have hq : cis q=cis (q+t)*cis (-t) := by rw [←cis_add]; ring_nf
  calc
    _ = ‖w*cis (q+t)‖*‖(Real.cos (Real.arcsin (η/v)):ℂ)-cis (-t)‖ := by
      rw [←norm_mul,mul_sub,mul_assoc w (cis (q+t)) (cis (-t)),←hq]
    _ ≤ v*Real.sin (Real.arcsin (η/v)) := by
      apply mul_le_mul _ _ (norm_nonneg _) vp.le
      · simpa [norm_mul] using hv
      · exact arc_disk _ _ (Real.arcsin_nonneg.mpr (div_nonneg he vp.le)) (Real.arcsin_le_pi_div_two _)
          (by simpa [abs_neg] using ht)
    _ = η := by rw [Real.sin_arcsin (by linarith [div_nonneg he vp.le] : -1 ≤ η/v) ((div_le_one vp).2 hlt.le)]; field_simp

theorem section_world (u : ℕ→ℤ) (g T v η a b d x : ℝ) (p : ℤ) (e : ℕ→ℝ)
  (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v) (hE : Good e (Real.arcsin (η/v))) :
  feasible u g T v η p (sectionObs u g T v η p (obsS u a b d x e)) x := by
  let k := x/(2*T*(p:ℝ)*g)
  have hk : 2*T*(p:ℝ)*g*k=x := by dsimp [k]; field_simp
  refine ⟨(k,k),drift T g k v a b d,fun _ _ _ _ => rfl,hk.symm,?_⟩
  intro j m l c
  rw [diag_truth u g T v k a b d p j m c.val l.val l.property c.property,hk]
  unfold sectionObs
  by_cases hc : c.val=(0,0)
  · simp [hc,cis,he]
  by_cases hl : l.val=0
  · simp [hc,hl,cis,he]
  simp only [hc,hl, or_self,if_false]
  have hh := C_bound u g T v p j m l.val hl c.val (he.trans hlt.le)
  have h5 := hE j (by omega)
  rcases l.property with h|h|h
  · simp only [h,if_pos, Int.cast_neg,Int.cast_one,neg_neg,one_mul,obsS] at *
    exact arc_small _ _ _ _ _ hh he hlt h5
  · exact (hl h).elim
  · have hn : (1:ℤ)≠ -1 := by decide
    simp only [h,if_neg hn,Int.cast_one,obsS,conj_cis,neg_one_mul,neg_add_rev]
    simp only [add_comm (-e j)]; exact arc_small _ _ _ _ _ (by simpa [h] using hh) he hlt
      (by simpa only [abs_neg] using h5)

theorem exact_iff (u : ℕ→ℤ) (g T v η : ℝ) (p : ℤ) (r : ℝ)
  (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v) :
  achievable u g T v η p r ↔ CanS u (Real.arcsin (η/v)) r := by
  constructor
  · rintro ⟨F,f⟩
    refine ⟨fun z => F (sectionObs u g T v η p z),?_⟩
    intro a b d x e h; exact f _ _ (section_world u g T v η a b d x p e hg hT hp he hlt h)
  · rintro ⟨E,hE⟩
    refine ⟨fun Y=> E (direct Y),?_⟩
    intro Y y hw; obtain ⟨a,b,d,e,hg',hy⟩ := known_reduction u g T v η p Y y he hlt hw
    change Near (E (direct Y)) y r
    rw [hy]; exact hE _ _ _ _ _ hg'

theorem known_exact_small (n : Bool) (g T v η : ℝ) (p : ℤ) (r : ℝ)
  (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v)
  (hs : (if n then 30 else 18)*Real.arcsin (η/v)<Real.pi) :
  achievable (code n) g T v η p r ↔ amp n (Real.arcsin (η/v))≤r := by
  rw [exact_iff _ g T v η p r hg hT hp he hlt,same_codes]
  exact exact_small n _ r (Real.arcsin_nonneg.mpr (div_nonneg he (he.trans hlt.le))) hs

theorem known_jump (g T v η : ℝ) (p : ℤ) (r : ℝ)
  (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v)
  (hs : Real.pi/30≤Real.arcsin (η/v)) (hf : achievable (code true) g T v η p r) :
  Real.pi/5≤r := by
  exact jump_lower hs ((same_codes ..).1 ((exact_iff _ g T v η p r hg hT hp he hlt).1 hf))
end CalShear
