import Witness
open Matrix Filter Set
open scoped Topology
namespace TorusExact
open TorusBridge
noncomputable section
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
def mkM (a b c : ℝ) : Mat := !![a,b;b,c]
def D0 (N : ℕ) : ℝ := (2*(N:ℝ))^2-1
def B0 (N : ℕ) : ℝ := (2*(N:ℝ)+1)^2-1
def vals (D B a b c : ℝ) : Fin 4 → ℝ :=
  ![D*a^2+B*b^2,D*c^2+B*b^2,
    D*((a+b)^2+(b+c)^2),D*((a-b)^2+(b-c)^2)]
def coeff (N : ℕ) : Fin 4 → ℝ :=
  let d := 2*(N:ℝ)
  ![d*(d+1),d*(d+1),d^2,d^2]
theorem parameter_range (N : ℕ) (hn : 1 ≤ N) : 0 < D0 N ∧ D0 N < B0 N := by
  have h : (1:ℝ) ≤ N := by exact_mod_cast hn
  dsimp [B0,D0]; constructor <;> nlinarith [sq_nonneg ((N:ℝ)-1)]
theorem mkM_pd {a b c : ℝ} (ha : 0<a) (hdet : 0<a*c-b^2) : (mkM a b c).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro x hx
    have hpos : 0 < (a*x 0+b*x 1)^2+(a*c-b^2)*(x 1)^2 := by
      by_cases h : x 1=0
      · have hh : x 0 ≠ 0 := by
          intro hz; apply hx; funext i; fin_cases i <;> simp [hz,h]
        simpa [h] using sq_pos_of_ne_zero (mul_ne_zero ha.ne' hh)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero h))
    simp [mkM,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    apply pos_of_mul_pos_right _ ha.le
    nlinarith only [hpos]
theorem reads_polynomial (N : ℕ) (hn : 1 ≤ N) (a b c : ℝ)
    (h : (mkM a b c).PosSemidef) (y : X) (j : Fin 4) :
    3*reads N (mkM a b c) y j = -(wt N)^2 * coeff N j * vals (D0 N) (B0 N) a b c j := by
  have he : matEnergy (mkM a b c) = en a b c := (matEnergy_eq _ h)
  have hq := probe_raw N hn a b c j y
  simp only [reads, he]
  change 3 * obs N a b c (probe j) y = _
  rw [hq]
  fin_cases j <;> simp [four,coeff,vals,B0,D0,MarkedPacket.xRead,MarkedPacket.yRead,
    MarkedPacket.plusRead,MarkedPacket.minusRead,MarkedPacket.centered_packet_second,real_card] <;> ring
def pol (D B a b c u v w : ℝ) : Fin 4 → ℝ :=
  ![D*a*u+B*b*v,D*c*w+B*b*v,D*((a+b)*(u+v)+(b+c)*(v+w)),
    D*((a-b)*(u-v)+(b-c)*(v-w))]
theorem polarization (D B a b c u v w t : ℝ) (j : Fin 4) :
    vals D B (a+t*u) (b+t*v) (c+t*w) j - vals D B (a-t*u) (b-t*v) (c-t*w) j =
    4*t*pol D B a b c u v w j := by
  fin_cases j <;> simp [vals,pol] <;> ring
theorem open_pair (a b c u v w : ℝ) (ha : 0<a) (hd : 0<a*c-b^2) :
    ∃ t : ℝ, 0<t ∧ (mkM (a+t*u) (b+t*v) (c+t*w)).PosDef ∧
                   (mkM (a-t*u) (b-t*v) (c-t*w)).PosDef := by
  have small (a b c u v w : ℝ) (ha : 0<a) (hd : 0<a*c-b^2) :
      ∀ᶠ t in 𝓝 (0:ℝ), (mkM (a+t*u) (b+t*v) (c+t*w)).PosDef := by
    have cp : Continuous (fun t : ℝ => a+t*u) := by fun_prop
    have cd : Continuous (fun t : ℝ => (a+t*u)*(c+t*w)-(b+t*v)^2) := by fun_prop
    have ap := (isOpen_lt (f:=fun _ : ℝ => (0:ℝ)) continuous_const cp).mem_nhds (x:=0) (by simpa using ha)
    have dp := (isOpen_lt (f:=fun _ : ℝ => (0:ℝ)) continuous_const cd).mem_nhds (x:=0) (by simpa using hd)
    filter_upwards [ap,dp] with t ht dt
    exact mkM_pd ht dt
  have p := small a b c u v w ha hd
  have m := small a b c (-u) (-v) (-w) ha hd
  have all := (p.and m).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  obtain ⟨t, h, hp, hm⟩ := ((show ∀ᶠ t in 𝓝[Set.Ioi 0] (0:ℝ), t ∈ Set.Ioi 0 from self_mem_nhdsWithin).and all).exists
  exact ⟨t,h,hp,by simpa [sub_eq_add_neg] using hm⟩
end
#print axioms parameter_range
#print axioms mkM_pd
#print axioms reads_polynomial
#print axioms polarization
#print axioms open_pair
end TorusExact
