import FiniteNoiseChord
noncomputable section
open Set SACQ SACQHardware SACQTwoRead SACQTwoRead.FiniteNoise
namespace FixedMenuGap
def value (p : Probe) := q p.c p.d p.e p.B p.A
/-- For the actual two-atom readout, a pointwise change of the probe polynomial
of at most δ changes the datum by at most δ, regardless of the admissible law. -/
theorem read_diff (p q' : Probe) {δ t:ℝ} (ht : I t)
    (hd : ∀ x, -1≤x → x≤1 → |value p x-value q' x|≤δ) :
    |readCurve p t-readCurve q' t| ≤ δ := by
  obtain ⟨s,hs,eq⟩ := realize t ht
  rw [←eq, ←readoutCurve p s hs, ←readoutCurve q' s hs]
  have bounds (i:Fin 2) := abs_le.mp (hd _ (s.loc i).1 (s.loc i).2)
  have a := mul_le_mul_of_nonneg_left (bounds 0).1 (s.pos 0)
  have b := mul_le_mul_of_nonneg_left (bounds 0).2 (s.pos 0)
  have c := mul_le_mul_of_nonneg_left (bounds 1).1 (s.pos 1)
  have d := mul_le_mul_of_nonneg_left (bounds 1).2 (s.pos 1)
  have mass := s.mass
  change 0 + s.w 0 + s.w 1=1 at mass
  have M := congrArg (·*δ) mass
  change |(0+s.w 0*value p (s.x 0)+s.w 1*value p (s.x 1))-
    (0+s.w 0*value q' (s.x 0)+s.w 1*value q' (s.x 1))| ≤ δ
  exact abs_le.mpr ⟨by linarith only [a,c,M],by linarith only [b,d,M]⟩
theorem rfun_lip {x y:ℝ} (hx:I x) (hy:I y) (h:x≤y) :
    rfun y-rfun x ≤ (4/81)*(y-x) := by
  have dx : 18 ≤ 30-16*x := by linarith [hx.2]
  have dy : 18 ≤ 30-16*y := by linarith [hy.2]
  have pos : 0<(30-16*x)*(30-16*y) := mul_pos (by linarith) (by linarith)
  have eq : rfun y-rfun x=16*(y-x)/((30-16*x)*(30-16*y)) := by
    unfold rfun; field_simp [show 30-16*x≠0 by linarith,show 30-16*y≠0 by linarith]; ring
  rw [eq,div_le_iff₀ pos]
  have D : (18:ℝ)*18 ≤ (30-16*x)*(30-16*y) := mul_le_mul dx dy (by norm_num) (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_left D (sub_nonneg.mpr h)]
theorem chord_lip {m h k:ℝ} (k0:0≤k) (kh:k≤h) (hl:I (m-h)) (hr:I (m+h)) :
    chord m h ≤ chord m k+(4/81)*(h-k) := by
  have il : I (m-k) := ⟨by linarith [hl.1],by linarith [hr.2]⟩
  have ir : I (m+k) := ⟨by linarith [hl.1],by linarith [hr.2]⟩
  rw [←gap _ _ hl hr, ←gap _ _ il ir]
  linarith only [rfun_lip ir hr (show m+k≤m+h by linarith),rfun_lip hl il (show m-h≤m-k by linarith)]
/-- Perturbation of both menu and noise, for an arbitrary fixed index type,
including physical diagonal biases and readout errors. -/
theorem transfer {ι:Type*} (P Q:ι→Probe) {a b δ:ℝ} (ha:0≤a) (hb:0≤b)
    (_hd:0≤δ) (hpos:0<a+δ) (hba:b≤a+δ)
    (near:∀ i x, -1≤x → x≤1 → |value (P i) x-value (Q i) x|≤δ) :
    minimax P a ≤ minimax Q b + (a+δ-b)/(27*(a+δ)) := by
  apply (minimax_iff P ha).mp
  apply (chordCriterion P ha).mpr
  intro m im
  let h := reach P a m
  have h0 : 0≤h := reach_nonneg P ha im
  obtain ⟨il,ir,cl⟩ := (reach_iff P ha h0).mp (le_rfl (a:=h))
  have hmax : h≤3/4 := by linarith only [il.1,ir.2]
  have cq : closeFor Q (a+δ) (m-h) (m+h) := by
    intro i
    obtain ⟨p1,p2⟩ := abs_le.mp (cl i)
    obtain ⟨l1,l2⟩ := abs_le.mp (read_diff _ _ il (near i))
    obtain ⟨r1,r2⟩ := abs_le.mp (read_diff _ _ ir (near i))
    exact abs_le.mpr ⟨by linarith only [p1,l1,r2],by linarith only [p2,l2,r1]⟩
  have big := (close_iff Q hpos.le h0).mp cq
  let k := h*b/(a+δ)
  have k0 : 0≤k := div_nonneg (mul_nonneg h0 hb) hpos.le
  have kh : k≤h := (div_le_iff₀ hpos).mpr (mul_le_mul_of_nonneg_left hba h0)
  have keq : k*(a+δ)=h*b := div_mul_cancel₀ _ hpos.ne'
  have small : k * menuD Q m ≤ b := by
    apply le_of_mul_le_mul_right (a:=a+δ) _ hpos
    calc
      k*menuD Q m*(a+δ) = (k*(a+δ))*menuD Q m := by ring
      _ = b*(h*menuD Q m) := by rw [keq]; ring
      _ ≤ b*(a+δ) := mul_le_mul_of_nonneg_left big hb
  have ikl : I (m-k) := ⟨by linarith [il.1],by linarith [ir.2]⟩
  have ikr : I (m+k) := ⟨by linarith [il.1],by linarith [ir.2]⟩
  have ks := (reach_iff Q hb k0).mpr ⟨ikl,ikr,(close_iff Q hb k0).mpr small⟩
  have r0 := reach_nonneg Q hb im
  obtain ⟨l,r,_⟩ := (reach_iff Q hb r0).mp le_rfl
  have cm := chordMono k0 ks l r
  have ub := (chordCriterion Q hb).mp ((minimax_iff Q hb).mpr (le_refl (minimax Q b))) m im
  have err : (4/81)*(h-k) ≤ (a+δ-b)/(27*(a+δ)) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hpos)).mpr
    nlinarith only [keq,mul_le_mul_of_nonneg_right hmax (sub_nonneg.mpr hba)]
  change chord m h ≤ _
  linarith only [chord_lip k0 kh il ir,cm,ub,err]
theorem menu_modulus {ι:Type*} (P Q:ι→Probe) {ε δ:ℝ} (he:0<ε) (hd:0≤δ)
    (near:∀ i x, -1≤x → x≤1 → |value (P i) x-value (Q i) x|≤δ) :
    |minimax P ε-minimax Q ε| ≤ δ/(27*(ε+δ)) := by
  have a := transfer P Q he.le he.le hd (by linarith : 0<ε+δ) (by linarith) near
  have b := transfer Q P he.le he.le hd (by linarith : 0<ε+δ) (by linarith)
    (fun i x hx hh => (abs_sub_comm _ _).trans_le (near i x hx hh))
  rw [show ε+δ-ε=δ by ring] at a b
  exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem noise_modulus {ι:Type*} (P:ι→Probe) {a b:ℝ} (hb:0≤b) (hba:b≤a) (ha:0<a) :
    0≤minimax P a-minimax P b ∧ minimax P a-minimax P b ≤ (a-b)/(27*a) := by
  have hi := transfer P P (δ:=0) ha.le hb (by norm_num) (by simpa) (by simpa)
    (fun i x _ _ => by simp)
  have hfeas := (minimax_iff P ha.le).mpr (le_refl _)
  obtain ⟨f,hf⟩ := hfeas
  have lo := (minimax_iff P hb).mp (show feasibleFor P b (minimax P a) from
    ⟨f,fun s hs y hy => hf s hs y (fun i => (hy i).trans hba)⟩)
  simp only [add_zero] at hi
  exact ⟨sub_nonneg.mpr lo,by linarith⟩
#print axioms read_diff
#print axioms rfun_lip
#print axioms chord_lip
#print axioms transfer
#print axioms menu_modulus
#print axioms noise_modulus
end FixedMenuGap
