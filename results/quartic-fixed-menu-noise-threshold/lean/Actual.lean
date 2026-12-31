import Chord
import Quartic
open SACQ SACQHardware SACQChord
noncomputable section
namespace SACQActual

def G (x : ℝ) := 1/(15/8-x)
def Z : ℝ := 15/8
def L : ℝ := 8/21
def H : ℝ := 8/9

theorem params (x : ℝ) (hx : I x) :
    L ≤ G x ∧ G x ≤ H ∧ tau Z (G x)=x ∧ rfun x=1/2+G x/16 := by
  have d : 0<(15/8:ℝ)-x := by linarith [hx.2]
  have c : 0<30-16*x := by linarith [hx.2]
  refine ⟨?_,?_,?_,?_⟩
  · unfold L G; apply (le_div_iff₀ d).mpr; linarith [hx.1]
  · unfold H G; apply (div_le_iff₀ d).mpr; linarith [hx.2]
  · unfold tau Z G; simp
  · unfold rfun G
    rw [show (30:ℝ)-16*x=16*(15/8-x) by ring]
    generalize he : (15/8:ℝ)-x=D at d ⊢
    field_simp [d.ne']

theorem rangeRealize (g : ℝ) (lo : L≤g) (hi : g≤H) :
    ∃ u : Two, ok u ∧ tr u=tau Z g := by
  have gl : 0<g := lt_of_lt_of_le (by norm_num [L]) lo
  apply realize
  unfold tau Z I
  have l : 1/g ≤21/8 := by apply (div_le_iff₀ gl).mpr; unfold L at lo; linarith
  have h : 9/8 ≤1/g := by apply (le_div_iff₀ gl).mpr; unfold H at hi; linarith
  constructor <;> linarith

theorem targetAt (g : ℝ) (hg : 0<g) : rfun (tau Z g)=1/2+g/16 := by
  unfold rfun tau Z
  have den : (30:ℝ)-16*(15/8 - 1/g)=16/g := by ring
  rw [den]; field_simp

/-- Endpoint *pairs exist as actual two-atom probability distributions*, at each
    base g in the admissible interval and each positive target increment k/16. -/
theorem realizeChord (c d e B A k g : ℝ) (hk : 0<k) (lo : L≤g) (hi : g+k≤H) :
    ∃ m n : Two, ok m ∧ ok n ∧ holdout 2 n-holdout 2 m=k/16 ∧
      integral n (q c d e B A)-integral m (q c d e B A)=gap Z B A k g := by
  have hg := lt_of_lt_of_le (by norm_num [L] : 0<L) lo
  have hkg : 0<g+k := by positivity
  obtain ⟨m,hm,em⟩ := rangeRealize g lo (by linarith)
  obtain ⟨n,hn,en⟩ := rangeRealize (g+k) (by linarith) hi
  refine ⟨m,n,hm,hn,?_,?_⟩
  · rw [(moments m hm).2.2.2,(moments n hn).2.2.2,em,en,targetAt _ hg,targetAt _ hkg]; ring
  · rw [quarticDifference m n hm hn,em,en]; unfold gap obs; ring

/-- The exact all-priors lower envelope, for signed readout, at fixed real
 target difference k/16. It applies to actual priors, not merely formal traces.
 The constant and lower coefficients of the probe are completely arbitrary. -/
theorem physicalMinimum (c d e B A k : ℝ) (hs : 0≤A) (hk : 0<k) (hlen : k≤H-L) :
    IsLeast {w : ℝ | ∃ m n : Two, ok m ∧ ok n ∧ holdout 2 n-holdout 2 m=k/16 ∧
                 integral n (q c d e B A)-integral m (q c d e B A)=w}
      (min (gap Z B A k L) (gap Z B A k (H-k))) := by
  constructor
  · by_cases l : gap Z B A k L≤gap Z B A k (H-k)
    · rw [min_eq_left l]; exact realizeChord c d e B A k L hk le_rfl (by linarith)
    · rw [min_eq_right (le_of_not_ge l)]; exact realizeChord c d e B A k (H-k) hk (by linarith) (by linarith)
  · rintro w ⟨m,n,hm,hn,dist,rfl⟩
    obtain ⟨ml,mu,mt,mf⟩ := params _ (moments m hm).1
    obtain ⟨nl,nu,nt,nf⟩ := params _ (moments n hn).1
    rw [(moments n hn).2.2.2,(moments m hm).2.2.2,nf,mf] at dist
    have nxt : G (tr m)+k=G (tr n) := by linarith only [dist]
    have mtop : G (tr m)≤H-k := by linarith only [nxt,nu]
    have low := actualEndpoint Z B A k L (G (tr m)) (H-k) hs hk (by norm_num [L]) ml mtop
    apply low.trans_eq
    rw [quarticDifference m n hm hn]; unfold gap obs
    rw [nxt,mt,nt]; ring

#print axioms params
#print axioms rangeRealize
#print axioms targetAt
#print axioms realizeChord
#print axioms physicalMinimum
end SACQActual

