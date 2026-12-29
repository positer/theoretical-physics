import Branch
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Ring.Real
noncomputable section
namespace SACQBranch
def lroot : ℝ := 92609680840303/100000000000000
def uroot : ℝ := 92609680840304/100000000000000

theorem existsUniqueSwitch : ∃! t : ℝ, t ∈ Set.Icc (0:ℝ) 1 ∧ P t=0 := by
  have hcont : Continuous P := by unfold P; fun_prop
  have l : 0 < P lroot := bracket.1
  have u : P uroot < 0 := bracket.2
  obtain ⟨t,⟨lo,hi⟩,z⟩ :=
    intermediate_value_Icc' (by norm_num [lroot,uroot] : lroot≤uroot)
      hcont.continuousOn (show 0∈Set.Icc (P uroot) (P lroot) from ⟨u.le,l.le⟩)
  have t0 : 0<t := lt_of_lt_of_le (by norm_num [lroot]) lo
  have t1 : t≤1 := hi.trans (by norm_num [uroot])
  refine ⟨t,⟨⟨t0.le,t1⟩,z⟩,?_⟩
  rintro b ⟨⟨hb0,hb1⟩,hz⟩
  have bp : 0<b := by
    rcases hb0.eq_or_lt with eq|lt
    · exfalso; rw [←eq] at hz; norm_num [P] at hz
    · exact lt
  rcases lt_trichotomy b t with lt|eq|gt
  · have h:=atMostOneRoot b t bp t1 lt hz; linarith
  · exact eq
  · have h:=atMostOneRoot t b t0 hb1 gt z; linarith

theorem bracketedSwitch : ∃ t : ℝ, lroot<t ∧ t<uroot ∧ P t=0 := by
  have hc : Continuous P := by unfold P; fun_prop
  have l : 0<P lroot := bracket.1
  have u : P uroot<0 := bracket.2
  obtain ⟨t,⟨a,b⟩,z⟩ :=
    intermediate_value_Icc' (by norm_num [lroot,uroot] : lroot≤uroot)
      hc.continuousOn (show 0∈Set.Icc (P uroot) (P lroot) from ⟨u.le,l.le⟩)
  refine ⟨t,lt_of_le_of_ne a ?_,lt_of_le_of_ne b ?_,z⟩
  · intro e; rw [←e] at z; linarith
  · intro e; rw [e] at z; linarith

#print axioms existsUniqueSwitch
#print axioms bracketedSwitch
theorem existsUniqueParameter (t : ℝ) (ht : 0≤t) (ht' : t≤1) :
    ∃! x : ℝ, x∈Set.Ioc (0:ℝ) (1/3) ∧ 2*x=s t*U x := by
  have u := mul_nonneg ht (sub_nonneg.mpr ht')
  have v := sq_nonneg (t-1/2)
  have nn : 0<21+16*t*(1-t) := by nlinarith only [u]
  have dd : 0<29-16*t*(1-t) := by nlinarith only [v]
  have sp : 0<s t := by unfold s; positivity
  have su : s t ≤40/63 := by
    unfold s
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [v]
  let f : ℝ→ℝ := fun x => s t*U x-2*x
  have cf : Continuous f := by dsimp [f,U]; fun_prop
  have x0 : 0<f 0 := by simpa [f,U] using sp
  have x1 : f (1/3)<0 := by
    dsimp [f,U]; norm_num; linarith only [su]
  obtain ⟨x,⟨lo,hi⟩,zero⟩ :=
    intermediate_value_Icc' (by norm_num : (0:ℝ)≤1/3)
      cf.continuousOn (show 0∈Set.Icc (f (1/3)) (f 0) from ⟨x1.le,x0.le⟩)
  have xp : 0<x := by
    rcases lo.eq_or_lt with e|lt
    · rw [←e] at zero; linarith only [zero,x0]
    · exact lt
  have decr (a b : ℝ) (ha : 0≤a) (ord : a<b) : f b < f a := by
    have s2:=pow_le_pow_left₀ ha ord.le 2
    have s4:=pow_le_pow_left₀ ha ord.le 4
    have hU : U b≤U a := by unfold U; nlinarith only [s2,s4]
    have q:=mul_le_mul_of_nonneg_left hU sp.le
    dsimp [f]; linarith only [q,ord]
  have eqx : 2*x=s t*U x := by change s t*U x-2*x=0 at zero; linarith
  refine ⟨x,⟨⟨xp,hi⟩,eqx⟩,?_⟩
  rintro b ⟨⟨bp,bu⟩,eqb⟩
  have fb : f b=0 := by dsimp [f]; linarith only [eqb]
  rcases lt_trichotomy b x with bx|e|xb
  · have q:=decr b x bp.le bx; linarith only [zero,fb,q]
  · exact e
  · have q:=decr x b xp.le xb; linarith only [zero,fb,q]

theorem physicalSwitch : ∃! t : ℝ, t∈Set.Icc (0:ℝ) 1 ∧
    ∃ x : ℝ, x∈Set.Ioc (0:ℝ) (1/3) ∧ 2*x=s t*U x ∧ Bₙ t/Bₑ t=x+x^3 := by
  obtain ⟨t,⟨it,z⟩,unique⟩ := existsUniqueSwitch
  obtain ⟨x,⟨ix,eq⟩,_⟩ := existsUniqueParameter t it.1 it.2
  have converted := (trueBranch t x it.1 it.2 ix.1 ix.2 eq).2.1
  refine ⟨t,⟨it,x,ix,eq,converted.mp z⟩,?_⟩
  rintro b ⟨ib,y,iy,hy,sh⟩
  apply unique b
  exact ⟨ib,(trueBranch b y ib.1 ib.2 iy.1 iy.2 hy).2.1.mpr sh⟩

#print axioms existsUniqueParameter
#print axioms physicalSwitch

end SACQBranch
