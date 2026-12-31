import TwoNearDesign
noncomputable section
open Set SACQ SACQHardware SACQClosed SACQBranch SACQOuter SACQChord SACQActual
open SACQTwoRead.FiniteNoise.Lower SACQTwoRead.FiniteNoise.Switch
namespace SACQTwoRead.FiniteNoise.TwoNear

/-- These are actual cubic Chebyshev polynomial values on the sample location. -/
theorem firstRead (x : ℝ) :
    let p := trueZ 0 (by norm_num) (by norm_num)
    q p.c p.d p.e p.B p.A x = 4*x^3 - 3*x := by
  norm_num [trueZ,z0,z1,z2,z3,z4,zc,zB,zA,q]; ring

theorem allMenusLower {ι : Type*} (pattern : ι → Probe) {v r : ℝ}
    (lo : 11/50≤v) (hi : v≤6/25) (h : feasibleFor pattern (eps v) r) : s v/63≤r := by
  obtain ⟨dp,du,sp,su,_,_,_,_,_,_⟩ := basicBounds lo hi
  obtain ⟨_,rd,cal⟩ := calibration dp
  have w : W v=3/2-rho (s v) := by rw [rd]; unfold width; ring
  have c := edgeInvisible sp su (by linarith) (by linarith) w cal
  have il : I (3/4-rho (s v)) := by rw [rd]; constructor <;> linarith
  have ir : I (3/4) := by constructor <;> norm_num
  have g := (menuPairs pattern _ _).mp h _ _ il ir (fun i => c (pattern i))
  linarith only [(abs_le.mp g).2,rightContrast su]

theorem exactPhysical {v : ℝ} (lo : 11/50≤v) (hi : v≤6/25) :
    minimax (two (trueZ 0 (by norm_num) (by norm_num)) (trueZ v (by linarith) (by linarith))) (eps v)=s v/63 ∧
    minimax (id : Probe → Probe) (eps v)=s v/63 ∧ bestTwo (eps v)=s v/63 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ep⟩ := basicBounds lo hi
  have f := actuallyFeasible lo hi
  have m := Near.certEq _ ep f (fun r h => allMenusLower _ lo hi h)
  have a := Near.certEq id ep (Near.toAll _ f) (fun r h => allMenusLower id lo hi h)
  let p := trueZ 0 (by norm_num) (by norm_num)
  let z := trueZ v (by linarith) (by linarith)
  let I2 := Set.range (fun u : Probe × Probe => minimax (two u.1 u.2) (eps v))
  have ne : minimax (two p z) (eps v)∈I2 := ⟨(p,z),rfl⟩
  have lb : ∀ r∈I2, s v/63≤r := by
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact allMenusLower _ lo hi ((minimax_iff (two i j) ep).mpr le_rfl)
  exact ⟨m,a,le_antisymm ((csInf_le (s:=I2) ⟨_,lb⟩ ne).trans m.le) (le_csInf ⟨_,ne⟩ lb)⟩

def hden (v : ℝ) := (1-v^2)*(1-v^4)
theorem epsFormula {v : ℝ} (lo : 11/50≤v) (hi : v≤6/25) :
    eps v=width v / (2*hden v) := by
  have va : 0≤v := by linarith
  have a := pow_le_pow_left₀ va hi 2
  have b := pow_le_pow_left₀ va hi 4
  norm_num at a b
  have h2 : 1-v^2≠0 := by linarith
  have h4 : 1-v^4≠0 := by linarith
  unfold eps zB zA zc z3 z4 W hden
  field_simp [h2,h4]; ring

theorem hdenBounds {v : ℝ} (lo : 11/50≤v) (hi : v≤6/25) :
    9/10<hden v ∧ v^2≤1/16 ∧ v^4≤1/256 := by
  have zl : 0≤v := by linarith
  have u : v≤1/4 := by linarith
  have p := pow_le_pow_left₀ zl u 2
  have f := pow_le_pow_left₀ zl u 4
  norm_num at p f
  refine ⟨?_,p,f⟩
  unfold hden
  have a := mul_le_mul (show 15/16 ≤ 1-v^2 by linarith)
    (show 255/256 ≤ 1-v^4 by linarith) (by norm_num : (0:ℝ)≤255/256) (by linarith)
  linarith

theorem epsDecreases : StrictAntiOn eps (Icc (11/50:ℝ) (6/25)) := by
  intro a ha b hb ab
  obtain ⟨hda,pa,fa⟩ := hdenBounds ha.1 ha.2
  obtain ⟨hdb,pb,fb⟩ := hdenBounds hb.1 hb.2
  have a0 : 0≤a := by linarith [ha.1]
  have b0 : 0≤b := by linarith [hb.1]
  have a4 : 0≤a^4 := pow_nonneg a0 4
  have abp : 0<b-a := sub_pos.mpr ab
  have ab1 : a+b≤1/2 := by linarith [ha.2,hb.2]
  have t := mul_nonneg (sq_nonneg b) (add_nonneg (sq_nonneg a) (sq_nonneg b))
  have wd : 1-a^4+(1-b^2)*(a^2+b^2)≤9/8 := by nlinarith only [pa,pb,t,a4]
  have w2 := mul_le_mul_of_nonneg_left wd (add_nonneg a0 b0)
  have w3 : (a+b)*(1-a^4+(1-b^2)*(a^2+b^2))≤9/16 := by linarith only [w2,ab1]
  have diff : hden a-hden b≤(b-a)*(9/16) := by
    have he := mul_le_mul_of_nonneg_left w3 abp.le
    unfold hden; nlinarith only [he]
  have exp : b-a≤width a-width b := by
    unfold width W; linarith only [pow_le_pow_left₀ a0 ab.le 3]
  obtain ⟨wdp,wdu,_⟩ := basicBounds ha.1 ha.2
  have w1 := mul_le_mul_of_nonneg_left diff wdp.le
  have wu := mul_le_mul_of_nonneg_right wdu.le (show 0≤(b-a)*(9/16:ℝ) by positivity)
  have g1 := mul_le_mul_of_nonneg_right exp (show 0≤hden a by linarith)
  have g2 := mul_lt_mul_of_pos_left hda abp
  rw [epsFormula ha.1 ha.2,epsFormula hb.1 hb.2]
  apply (div_lt_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith only [w1,wu,g1,g2,abp]

theorem epsContinuous : ContinuousOn eps (Icc (11/50:ℝ) (6/25)) := by
  have a : Continuous width := by unfold width W; fun_prop
  have b : Continuous (fun x : ℝ => 2*hden x) := by unfold hden; fun_prop
  apply ContinuousOn.congr (a.continuousOn.div b.continuousOn ?_)
  · intro x hx
    exact epsFormula hx.1 hx.2
  · intro x hx
    have h := (hdenBounds hx.1 hx.2).1
    change 2*hden x≠0; linarith

theorem noiseIndexed {ε : ℝ} (lo : eps (6/25)≤ε) (hi : ε≤eps (11/50)) :
    ∃! v : ℝ, v∈Icc (11/50:ℝ) (6/25) ∧ eps v=ε := by
  obtain ⟨v,iv,ev⟩ := intermediate_value_Icc' (by norm_num : (11/50:ℝ)≤6/25) epsContinuous ⟨lo,hi⟩
  refine ⟨v,⟨iv,ev⟩,?_⟩
  rintro y ⟨iy,ey⟩
  exact epsDecreases.injOn iy iv (ey.trans ev.symm)

#print axioms exactPhysical
#print axioms noiseIndexed
end SACQTwoRead.FiniteNoise.TwoNear
