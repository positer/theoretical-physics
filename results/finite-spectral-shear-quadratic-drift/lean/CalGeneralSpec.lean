import CalGeneral
import Cal40Upper
noncomputable section
namespace CalShear
open PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC RawSection
open scoped BigOperators
/-- Intrinsic source spectrum on a positive spatial and signed angular band;
the coefficients are one common static density, independent of h and j. -/
def sval (c : Blocks→ℂ) (x w : Bool) (j : ℕ) : ℂ :=
  ∑ k : Fin 5, c (x,w,k)*(zeta 5^(-(j:ℤ)))^(k:ℕ)
def spos (x w : Bool) (c : Blocks→ℂ) (g T : ℝ) (h : Disp) (j : ℕ) :=
 (1/40:ℂ)*dsplit (if x then ax2 else ax1) (sgn w) j T g h*sval c x w j
def fullSpec (c : Blocks→ℂ) (g T : ℝ) (h : Disp) (j : ℕ) (m : Mode) (l : ℤ) :=
 (if (0,0)=m ∧ l=0 then 1 else 0)+
 ∑ x : Bool, ∑ w : Bool,
    (filter ((if x then ax2 else ax1)=m ∧ sgn w=l) (spos x w c g T h j) +
    filter (negc (if x then ax2 else ax1)=m ∧ -(sgn w)=l) (star (spos x w c g T h j)))

theorem general_forward (c : Blocks→ℂ) (x l : Bool) (g T : ℝ) (h : Disp)
    (j : ℕ) (hj : j<5) (hT : 0<T) :
  let q : Mode := if x then ax2 else ax1
  let E := lcEnergy (spinB defaultL) (radialB T freq) g 0 g h (0,0) (1/2)
  (∑ k : Fin 5, (c (x,l,k)/40)*
      cis (-(j*T)*(E (emb baxis ((x,l,k),true))-E (emb baxis ((x,l,k),false))))) =
   (1/40:ℂ)*dsplit q (sgn l) j T g h*sval c x l j := by
  dsimp only
  let q := if x then ax2 else ax1
  have factor (k : Fin 5) :
    let b : Blocks := (x,l,k)
    let E := lcEnergy (spinB defaultL) (radialB T freq) g 0 g h (0,0) (1/2)
    c b/40*cis (-(j*T)*(E (emb baxis (b,true))-E (emb baxis (b,false)))) =
      (1/40:ℂ)*dsplit q (sgn l) j T g h*
      (c (x,l,k)*cis (-(j*T)*(2*Real.pi*(k:ℕ)/(5*T)))) := by
    dsimp only
    rw [gap_of_whole]
    change c (x,l,k)/40*cis (-(j*T)*(2*Real.pi*(k:ℕ)/(5*T)+g-(sgn l:ℝ)*g*dotDisp q h))=_
    have id : -(j*T)*(2*Real.pi*(k:ℕ)/(5*T)+g-(sgn l:ℝ)*g*dotDisp q h) =
        -(j*T)*(g-(sgn l:ℝ)*g*dotDisp q h)+ -(j*T)*(2*Real.pi*(k:ℕ)/(5*T)) := by ring
    rw [id,cis_add]; unfold dsplit; ring
  simp_rw [factor]
  rw [← Finset.mul_sum]
  congr 1
  unfold sval
  apply Finset.sum_congr rfl; intro k _
  rw [root_phase]; congr 2; field_simp

set_option maxHeartbeats 400000 in
theorem general_spectrum (c : Blocks→ℂ) (hc : ∀b, ‖c b‖≤1) (g T : ℝ) (h : Disp) (j : ℕ) (hj : j<5)
  (hT : 0<T) (m : Mode) (l : ℤ) (hl : angular l) :
  bg (blockDevice c hc g T h) T j m l = fullSpec c g T h j m l := by
  rw [general_formula c hc _ _ _ _ _ _ hl]
  let E := lcEnergy (spinB defaultL) (radialB T freq) g 0 g h (0,0) (1/2)
  let fw (b : Blocks) := c b/40*cis (-(j*T)*(E (emb baxis (b,true))-E (emb baxis (b,false))))
  let DC : ℂ := if (0,0)=m ∧ l=0 then 1 else 0
  have hdc : (∑ _ : Blocks, if (0,0)=m ∧ l=0 then (2/40:ℂ) else 0)=DC := by
    unfold DC; split_ifs <;> norm_num [Blocks]
  change (∑ i : Blocks, ((if (0,0)=m ∧ l=0 then (2/40:ℂ) else 0)+filter (baxis i=m ∧ signedL defaultL i=l) (fw i)+filter (negc (baxis i)=m ∧ -(signedL defaultL i)=l) (star (fw i))))=_
  simp only [Finset.sum_add_distrib,hdc]
  change DC + _ + _ = DC + _
  rw [add_assoc]; congr 1
  have dir (x w : Bool) : (∑ k : Fin 5, fw (x,w,k)) = spos x w c g T h j :=
    general_forward c x w g T h j hj hT
  change (∑ i : Bool×Bool×Fin 5, filter _ (fw i)) +
         (∑ i : Bool×Bool×Fin 5, filter _ (star (fw i)))=_
  simp only [Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro w _
  change (∑ k : Fin 5, filter ((if x then ax2 else ax1)=m ∧ sgn w=l) (fw (x,w,k)))+
      (∑ k : Fin 5, filter (negc (if x then ax2 else ax1)=m ∧ -sgn w=l) (star (fw (x,w,k))))=_
  unfold filter
  split_ifs <;> simp [dir] <;> rw [← map_sum,dir]

theorem gener_selected (c : Blocks→ℂ) (hc : ∀b,‖c b‖≤1) (g T : ℝ) (h : Disp) (j : Fin 5) (hT : 0<T) :
 bg (blockDevice c hc g T h) T j e2 (-1) =
 (1/40:ℂ)*cis (-(j:ℝ)*T*(g+g*h.2))*sval c true false j := by
 rw [general_spectrum _ _ _ _ _ _ j.isLt hT _ _ (Or.inl rfl)]
 norm_num [fullSpec,Fintype.sum_bool,spos,filter,negc,sgn,dsplit,dotDisp,ax1,ax2,e2]
 <;> congr 3 <;> ring

theorem cfun_sval (ψ : ℕ→ℝ) (x w : Bool) (j : Fin 5) :
  sval (cfun ψ) x w j = cis ((sgn w:ℝ)*ψ j) := by
  unfold sval
  let f:=fun n : ℕ=>cis ((sgn w:ℝ)*ψ n)
  let G:=fun k : ℕ=>coeff f k*(zeta 5^(-(j:ℤ)))^k
  change (∑ k : Fin 5,G k.val)=f j
  rw [Fin.sum_univ_eq_sum_range G 5]; exact synth f j j.isLt
end CalShear
