import Cal40Risk
import CalRegWorld
noncomputable section
namespace ColdGate
open PhaseLC RetainedLC SignedLC ClockLC PulseLC QuadLC SwitchLC RawSection CalShear

def singleDC (Y : Full) (v : ℝ) := ∀ (j:Fin 5) (c:Control), Y j (0,0) zband c = (40*v:ℝ)
def canSingle (u : ℕ→ℤ) (g T v η δ : ℝ) (p : ℤ) (r : ℝ) :=
 ∃ F : Full→ℝ, ∀ Y y, Author40 u g T v η δ p false Y y → singleDC Y v → Near (F Y) y r

theorem singleDC_equiv (u : ℕ→ℤ) (g T v η δ : ℝ) (p : ℤ) (r : ℝ)
  (hg : 0<g) (hT : 0<T) (hp : 0<p) (he : 0≤η) (hlt : η<v) (hd : 0≤δ) :
  canSingle u g T v η δ p r ↔ CanS u (radius v η δ) r := by
 constructor
 · rintro ⟨F,hF⟩
   apply (author_exact_iff u g T v η δ p true r hg hT hp he hlt hd).1
   refine ⟨F,?_⟩
   rintro Y y ⟨h,c,hc,D,kg,hy,s,dc,disk⟩
   refine hF Y y ⟨h,c,hc,D,kg,hy,s,fun _=>dc rfl,disk⟩ ?_
   intro j ctrl
   simpa using (dc rfl j (0,0) ctrl)
 · intro G
   obtain ⟨F,hF⟩ := (author_exact_iff u g T v η δ p false r hg hT hp he hlt hd).2 G
   exact ⟨F,fun Y y hy _ => hF Y y hy⟩

theorem raw_strict_threshold (v η δ H : ℝ) (hη : 0≤η) (hηv : η<v)
 (hδ : 0≤δ) (hp : 0≤H) (hq : H≤Real.pi/2) :
 radius v η δ < H ↔ η/v < Real.sin (max (H/2) (H-δ)) := by
 unfold radius
 rw [threshold_lt]
 apply Real.arcsin_lt_iff_lt_sin
 · have hv := hη.trans_lt hηv
   constructor
   · linarith [div_nonneg hη hv.le]
   · exact (div_le_one hv).2 hηv.le
 · constructor
   · linarith [le_max_left (H/2) (H-δ), Real.pi_pos]
   · exact max_le (by linarith) (by linarith)

theorem registered_real_alias (u : ℕ→ℤ) (su : ∀j,u j=1 ∨ u j= -1)
  (g T v x : ℝ) (p : ℤ) (hg : 0<g) (hT : 0<T) (hp : 0<p) (hv : 0<v) :
 ∃ Y : Full, ∀ k : ℤ, Reg40 u g T v 0 p true Y (x+k*Real.pi) := by
 let z:=obsS u 0 0 0 x (fun _=>0)
 refine ⟨section40 u g T v 0 0 p z,?_⟩
 intro k
 have hz : obsS u 0 (0+k*Real.pi) 0 (x+k*Real.pi) (fun _=>0)=z := by
   funext j; exact rep_phasor u su 0 0 0 x 0 k j
 have hg0 : Good (fun _=>0) (Real.arcsin (0/v)+min (Real.arcsin (0/v)) 0) := by intro j _; simp
 rw [←hz]
 exact section40_registered u g T v 0 0 0 (0+k*Real.pi) 0 _ p _ hg hT hp le_rfl hv le_rfl rfl hg0

theorem no_real_bound (u : ℕ→ℤ) (su : ∀j,u j=1 ∨ u j= -1)
  (g T v : ℝ) (p : ℤ) (hg : 0<g) (hT : 0<T) (hp : 0<p) (hv : 0<v)
  (F : Full → ℝ) (r : ℝ) :
 ∃ Y x, Reg40 u g T v 0 p true Y x ∧ r < |F Y-x| := by
 obtain ⟨Y,hY⟩ := registered_real_alias u su g T v 0 p hg hT hp hv
 obtain ⟨k,hk⟩ := exists_int_gt ((F Y+r)/Real.pi)
 have hk' := (div_lt_iff₀ Real.pi_pos).mp hk
 refine ⟨Y,0+k*Real.pi,hY k,?_⟩
 linarith only [hk',neg_le_abs (F Y-(0+(k:ℝ)*Real.pi))]
#print axioms singleDC_equiv
#print axioms raw_strict_threshold
#print axioms registered_real_alias
#print axioms no_real_bound
end ColdGate
