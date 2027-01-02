import Cells
noncomputable section
open SACQHardware
namespace SACQTwoRead
namespace ZLocal

def T (v : ℝ) := (v+v^3)/2
def P (v : ℝ) := T v-(1-v^2)/2
def J (v : ℝ) := T v+(1-v^2)/2
def K (v : ℝ) := (1-v^2)*(1-v^4)^2
def U (v : ℝ) := 1-2*v^2-3*v^4
def R (v : ℝ) := 4*(1+2*v^3-v^4)
def M (v : ℝ) := 8*v
def c0 (v : ℝ) := 1-R v*(P v)^2/K v
def c1 (v : ℝ) := (R v*(2*P v+(P v)^2)-M v*(P v)^2)/K v
def c2 (v : ℝ) := (M v*(2*P v+(P v)^2)-R v*(1+2*P v))/K v
def c3 (v : ℝ) := 4*U v/K v
def c4 (v : ℝ) := M v/K v
def z (v : ℝ) := q (c0 v) (c1 v) (c2 v) (c3 v) (c4 v)
def D (v : ℝ) := 1/((1-v^2)*(1-v^4))
private theorem bounds {v : ℝ} (h : 0≤v) (u : v≤2/5) :
    v^2≤4/25 ∧ v^3≤8/125 ∧ v^4≤16/625 := by
  constructor
  · have a := pow_le_pow_left₀ h u 2; norm_num at a; exact a
  constructor
  · have a := pow_le_pow_left₀ h u 3; norm_num at a; exact a
  · have a := pow_le_pow_left₀ h u 4; norm_num at a; exact a

theorem nodeOrder {v : ℝ} (hv : 0≤v) (h : v≤2/5) :
    -1 < P v ∧ P v<J v ∧ J v<1 := by
  obtain ⟨a,b,_⟩ := bounds hv h
  unfold P J T
  constructor
  · linarith [sq_nonneg v, pow_nonneg hv 3]
  constructor <;> linarith [sq_nonneg v]

theorem kpos {v : ℝ} (hv : 0≤v) (h : v≤2/5) : 0<K v := by
  obtain ⟨a,_,b⟩ := bounds hv h
  exact mul_pos (by linarith) (sq_pos_of_pos (by linarith))

theorem factors (v x : ℝ) (hk : K v ≠ 0) :
    K v*(1-z v x)=(1-x)*(x-P v)^2*(8*v*x+4*(1+2*v^3-v^4)) ∧
    K v*(1+z v x)=(1+x)*(x-J v)^2*(8*v*x+4*(1-2*v^3-v^4)) := by
  unfold z q c0 c1 c2 c3 c4
  constructor <;> field_simp [hk] <;> simp only [K,M,R,P,J,T,U] <;> ring

theorem legalZ {v : ℝ} (hv : 0≤v) (h : v≤2/5) :
    hw (c0 v) (c1 v) (c2 v) (c3 v) (c4 v) := by
  have hk := kpos hv h
  obtain ⟨_,b,c⟩ := bounds hv h
  intro x xl xu
  obtain ⟨f,g⟩ := factors v x hk.ne'
  have s : 0≤8*v*x+4*(1-2*v^3-v^4) := by
    nlinarith only [b,c,h,mul_nonneg hv (show 0≤1+x by linarith)]
  have s' : 0≤8*v*x+4*(1+2*v^3-v^4) := by linarith [pow_nonneg hv 3]
  have u : 0≤K v*(1-z v x) := by rw [f]; exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) s'
  have l : 0≤K v*(1+z v x) := by rw [g]; exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) s
  change |z v x| ≤ 1
  obtain u := (mul_nonneg_iff_of_pos_left hk).mp u
  obtain l := (mul_nonneg_iff_of_pos_left hk).mp l
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def probe (v : ℝ) (h : 0≤v) (u : v≤2/5) : Probe :=
  ⟨c0 v,c1 v,c2 v,c3 v,c4 v,legalZ h u⟩

theorem alternating {v : ℝ} (hv : 0≤v) (h : v≤2/5) :
    z v (-1) = -1 ∧ z v (P v) = 1 ∧ z v (J v) = -1 ∧ z v 1 = 1 := by
  have hk := (kpos hv h).ne'
  have a := (factors v (-1) hk).2
  have b := (factors v (P v) hk).1
  have c := (factors v (J v) hk).2
  have d := (factors v 1 hk).1
  norm_num at a b c d
  rcases a with he | he
  · exact (hk he).elim
  rcases b with hf | hf
  · exact (hk hf).elim
  rcases c with hg | hg
  · exact (hk hg).elim
  rcases d with hh | hh
  · exact (hk hh).elim
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem tangentAt (v t : ℝ) (hv : 0≤v) (h : v≤2/5) :
    slope (probe v hv h) t = (U v+4*v*t)/K v := by
  change (4*U v/K v+2*t*(M v/K v))/4=_
  unfold M; ring

theorem extremalAt (v : ℝ) (hv : 0≤v) (h : v≤2/5) :
    slope (probe v hv h) (T v) = D v := by
  rw [tangentAt]
  obtain ⟨a,_,b⟩ := bounds hv h
  have n1 : 1-v^2≠0 := by linarith
  have n2 : 1-v^4≠0 := by linarith
  unfold T U D K
  field_simp [n1,n2]
  ring

/-- Denominator-cleared divided-difference dual. No polynomial norm is assumed. -/
theorem fourNodes (u : Probe) (p j : ℝ) :
  (4*((p+1)*(j+1)*2*(j-p)*(1-p)*(1-j)))*slope u ((p+j)/2) =
  -((j-p)*(1-p)*(1-j))*q u.c u.d u.e u.B u.A (-1)
  +((j+1)*2*(1-j))*q u.c u.d u.e u.B u.A p
  -((p+1)*2*(1-p))*q u.c u.d u.e u.B u.A j
  +((p+1)*(j+1)*(j-p))*q u.c u.d u.e u.B u.A 1 := by
  unfold slope q; ring

theorem abs_slope_le {v : ℝ} (hv : 0≤v) (h : v≤2/5) (u : Probe) :
    |slope u (T v)| ≤ D v := by
  let p := P v; let j := J v
  let qa := q u.c u.d u.e u.B u.A
  have ord := nodeOrder hv h
  have o1 : -1<p := ord.1; have o2 : p<j := ord.2.1; have o3 : j<1 := ord.2.2
  let a := (j-p)*(1-p)*(1-j)
  let b := (j+1)*2*(1-j)
  let c := (p+1)*2*(1-p)
  let d := (p+1)*(j+1)*(j-p)
  let w := 4*((p+1)*(j+1)*2*(j-p)*(1-p)*(1-j))
  have pa : 0<p+1 := by linarith
  have ja : 0<j+1 := by linarith
  have dp : 0<1-p := by linarith
  have dj : 0<1-j := by linarith
  have jp : 0<j-p := by linarith
  have pos : 0<w := by dsimp [w]; positivity
  have a0 : 0≤a := by dsimp [a]; positivity
  have b0 : 0≤b := by dsimp [b]; positivity
  have c0' : 0≤c := by dsimp [c]; positivity
  have d0 : 0≤d := by dsimp [d]; positivity
  have m : (p+j)/2 = T v := by dsimp [p,j,P,J]; ring
  obtain ⟨z1,z2,z3,z4⟩ := alternating hv h
  have ref := fourNodes (probe v hv h) p j
  rw [m,extremalAt] at ref
  change w*D v = -a*z v (-1)+b*z v (P v)-c*z v (J v)+d*z v 1 at ref
  rw [z1,z2,z3,z4] at ref
  have el := fourNodes u p j
  rw [m] at el
  change w*slope u (T v) = -a*qa (-1)+b*qa p-c*qa j+d*qa 1 at el
  obtain ⟨hm,hm'⟩ := abs_le.mp (u.legal (-1) (by norm_num) (by norm_num))
  obtain ⟨hp,hp'⟩ := abs_le.mp (u.legal p o1.le (by linarith))
  obtain ⟨hj,hj'⟩ := abs_le.mp (u.legal j (by linarith) o3.le)
  obtain ⟨he,he'⟩ := abs_le.mp (u.legal 1 (by norm_num) (by norm_num))
  change -1 ≤ qa (-1) at hm; change qa (-1) ≤ 1 at hm'
  change -1 ≤ qa p at hp; change qa p ≤ 1 at hp'
  change -1 ≤ qa j at hj; change qa j ≤ 1 at hj'
  change -1 ≤ qa 1 at he; change qa 1 ≤ 1 at he'
  apply abs_le.mpr
  constructor
  · apply (mul_le_mul_iff_right₀ pos).mp
    linarith only [ref,el,mul_le_mul_of_nonneg_left hm' a0,mul_le_mul_of_nonneg_left hp b0,
      mul_le_mul_of_nonneg_left hj' c0',mul_le_mul_of_nonneg_left he d0]
  · apply (mul_le_mul_iff_right₀ pos).mp
    linarith only [ref,el,mul_le_mul_of_nonneg_left hm a0,mul_le_mul_of_nonneg_left hp' b0,
      mul_le_mul_of_nonneg_left hj c0',mul_le_mul_of_nonneg_left he' d0]

theorem attainedSupport {v : ℝ} (hv : 0≤v) (h : v≤2/5) :
    IsGreatest (Set.range (fun u : Probe => |slope u (T v)|)) (D v) := by
  refine ⟨⟨probe v hv h,?_⟩,?_⟩
  · change |slope (probe v hv h) (T v)|=D v
    rw [extremalAt]; apply abs_of_nonneg
    obtain ⟨a,_,b⟩ := bounds hv h
    exact div_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))
  · rintro x ⟨u,rfl⟩; exact abs_slope_le hv h u
end ZLocal
end SACQTwoRead
