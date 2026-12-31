import SwitchModel
noncomputable section
namespace SwitchLC
open QuadLC PhaseLC
theorem balls_meet {u x y r : ℝ} (a : Near u x r) (b : Near u y r) :
    ∃ n : ℤ, |y-x-n*Real.pi|≤2*r := by
  obtain ⟨k,hk⟩ := a; obtain ⟨l,hl⟩ := b
  refine ⟨k-l,?_⟩; push_cast
  obtain ⟨a1,a2⟩ := abs_le.mp hk; obtain ⟨b1,b2⟩ := abs_le.mp hl
  apply abs_le.mpr; constructor <;> linarith
theorem lattice_lower {d s : ℝ} (hp : s≤d) (hn : s≤Real.pi-d) (k : ℤ) :
    s ≤ |d-k*Real.pi| := by
  by_cases hk : 0<k
  · have hh : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
    have := mul_le_mul_of_nonneg_right hh Real.pi_pos.le
    exact le_trans (by linarith : s≤ -(d-k*Real.pi)) (neg_le_abs _)
  · have hh : (k:ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hk
    exact le_trans (by linarith [mul_nonpos_of_nonpos_of_nonneg hh Real.pi_pos.le] : s≤d-k*Real.pi) (le_abs_self _)

def amp (n : Bool) (ρ : ℝ) := if n then 3*ρ/4 else 9*ρ/8
def qa (n : Bool) : ℝ := if n then 4/3 else 8/9
def qb (n : Bool) : ℝ := if n then 1 else -5/9
def qd (n : Bool) : ℝ := if n then -2/3 else -2/9
def silent (n : Bool) (u : ℝ) (j : ℕ) := enc (code n) u j - u*pol (qa n) (qb n) (qd n) j
theorem silent_obs (n : Bool) (u : ℝ) : obs n (u*qa n) (u*qb n) (u*qd n) u (silent n u) = fun _ => 1 := by
  funext j; simp only [obs,phase,silent,pol]; rw [show _ - enc (code n) u j + (enc (code n) u j - _) = 0 by ring]; simp [cis]
theorem silent_good (n : Bool) (ρ : ℝ) (hρ : 0≤ρ) (u : ℝ) (hu : |u|≤amp n ρ) :
    Good (silent n u) ρ := by
  intro j hj
  have ⟨hl,hh⟩ := abs_le.mp hu
  cases n <;> interval_cases j <;> norm_num [amp,silent,code,qa,qb,qd,pol,enc] at * <;> first | linarith | (apply abs_le.mpr; constructor <;> linarith)
theorem local_lower (n : Bool) (ρ r : ℝ) (hρ : 0≤ρ) (small : 4*amp n ρ≤Real.pi)
    (h : Can n ρ r) : amp n ρ≤r := by
  obtain ⟨D,H⟩ := h
  let u := amp n ρ
  have up : 0≤u := by dsimp [u,amp]; cases n <;> simp <;> positivity
  have h0 (x : ℝ) (hx : |x|≤u) : Near (D (fun _=>1)) x r := by
    have g := H (x*qa n) (x*qb n) (x*qd n) x (silent n x) (silent_good _ _ hρ _ hx)
    rwa [silent_obs] at g
  obtain ⟨k,hk⟩ := balls_meet (h0 (-u) (by simp [abs_of_nonneg up])) (h0 u (by simp [abs_of_nonneg up]))
  have hh := lattice_lower (d:=u- -u) (s:=2*u) (by linarith) (by dsimp [u] at *; linarith) k
  linarith
theorem exact_small (n : Bool) (ρ r : ℝ) (hρ : 0≤ρ)
    (hs : (if n then 30 else 18)*ρ < Real.pi) : Can n ρ r ↔ amp n ρ ≤ r := by
  constructor
  · apply local_lower _ _ _ hρ
    cases n <;> norm_num [amp] at * <;> linarith
  · intro hr
    cases n
    · refine ⟨oldD,fun a b d x e g => ?_⟩
      obtain ⟨k,hk⟩ := old_upper a b d x ρ e g (by simpa using hs)
      exact ⟨k,hk.trans hr⟩
    · refine ⟨newD,fun a b d x e g => ?_⟩
      obtain ⟨k,hk⟩ := new_upper a b d x ρ e g (by simpa using hs)
      exact ⟨k,hk.trans hr⟩

def driftFlag (j : ℕ) : ℝ := if j=1 ∨ j=4 then 1 else -1
theorem pair_jump :
    obs true (Real.pi/15) (Real.pi/3) (2*Real.pi/15) (3*Real.pi/5)
        (fun j=>Real.pi/30*driftFlag j) =
      obs true 0 0 0 0 (fun j=> -(Real.pi/30)*driftFlag j) := by
  funext j; obtain ⟨j,hj⟩ := j
  change cis _=cis _; apply (cis_same _ _).2; apply (period_cis _).2
  refine ⟨if j=3 then 2 else if j=4 then 3 else 0,?_⟩
  interval_cases j <;> norm_num [phase,pol,enc,code,driftFlag] <;> ring
theorem jump_lower {ρ r : ℝ} (hρ : Real.pi/30≤ρ) (h : Can true ρ r) : Real.pi/5≤r := by
  obtain ⟨D,H⟩ := h
  have gp : Good (fun j=>Real.pi/30*driftFlag j) ρ := by
    intro j _; dsimp [driftFlag]; split <;> simpa [abs_of_nonneg (by positivity : 0≤Real.pi/30)] using hρ
  have gm : Good (fun j=> -(Real.pi/30)*driftFlag j) ρ := by
    intro j hj; simpa using gp j hj
  have a := H 0 0 0 0 _ gm
  have b := H (Real.pi/15) (Real.pi/3) (2*Real.pi/15) (3*Real.pi/5) _ gp
  rw [pair_jump] at b
  obtain ⟨k,hk⟩ := balls_meet a b
  have hh := lattice_lower (d:=3*Real.pi/5-0) (s:=2*Real.pi/5) (by linarith [Real.pi_pos]) (by linarith) k
  linarith
end SwitchLC
