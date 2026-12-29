import Confidence
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace ARM05.Cap
noncomputable section
open Classical ARM05.Physical ARM05.Rect
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One block for one actually interrogated subset. -/
theorem one_block_tail {N D:ℕ} (ν:Measure ARM05.MarginInterval) [IsProbabilityMeasure ν]
    (g:Model V D) (A:Finset V) (hN:0<N) {u:ℝ} (hu:0<u) :
    (Measure.pi (fun _:Fin N=>read ν g.inc A 1)).real
      {z|u≤|sampleMean moment z-graphMoment ν g.inc A|}≤1/(N:ℝ)/u^2 := by
  let law:=read ν g.inc A 1
  letI : IsProbabilityMeasure law := by dsimp [law,read];infer_instance
  let P := Measure.pi (fun _:Fin N=>law)
  have hc := meas_ge_le_variance_div_sq
      (ARM05.Leaves.finite_mem2 P (@sampleMean _ (@moment A _ 1) N)) hu
  change Measure.pi (fun _:Fin N=>law) _≤_ at hc
  rw [mean_iid law _ hN,read_mean ν g.inc A (by decide : 0<1),variance_iid law _ hN] at hc
  have hv:=variance_nonneg (@moment A _ 1) law
  calc
    _ ≤ variance (@moment A _ 1) law/N/u^2 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hc).trans_eq (ENNReal.toReal_ofReal (by positivity))
    _ ≤ _ := by gcongr; exact one_var ν g A

/-- Explicit robust hard-cap schedule: K subsets, 2k+1 blocks of N fresh
snapshots per subset, one physical read for each label in that subset.
With N fixed using only known parameters, total snapshots grow logarithmically
in target failure probability. Not a sharp sample-size result in D or n. -/
theorem cap_logconfidence {D N:ℕ} (ν:Measure ARM05.MarginInterval) [IsProbabilityMeasure ν]
    (H:ℝ→ℝ) (cal:Calibration ν H) {a b:ℝ} (ha:a∈Ioo (0:ℝ) (1/2))
    (hb:b∈Ioo (0:ℝ) (1/2)) (hab:a<b) (t:ℕ) (ad:D<2^t ∨ Fintype.card V≤t+1)
    (g:Model V D) (hN:0<N) (k:ℕ) (budget:1/(N:ℝ)/(rmin V D H a b)^2≤1/8) :
    let u:=rmin V D H a b
    let block:=fun A:Selected V (t+1)=> Measure.pi (fun _:Fin N=>read ν g.inc A.1 1)
    let session:=fun A:Selected V (t+1)=>Measure.pi (fun _:Fin (2*k+1)=>block A)
    let stat:=fun (w:(A:Selected V (t+1))→Fin (2*k+1)→Fin N→A.1→Fin 1→Bool)
        (A:Selected V (t+1))=>middle (fun j=>sampleMean moment (w A j))
    (Measure.pi session).real {w|∃ K:Finset V,K.Nonempty ∧ output D (t+1) ν u (stat w) K≠multiplicity g.inc K}
       ≤ Fintype.card (Selected V (t+1)) * Real.exp (-9*((2*k+1:ℕ):ℝ)/32) := by
  intro u block session stat
  have hu : 0<u := rmin_pos D H hab (cal.positive _ ha)
  let reach := Real.exp (-9*((2*k+1:ℕ):ℝ)/32)
  let event (A:Selected V (t+1)) := {z:Fin (2*k+1)→Fin N→A.1→Fin 1→Bool|
       u≤|middle (fun j=>sampleMean moment (z j)) - graphMoment ν g.inc A.1|}
  let bad (A:Selected V (t+1)) : Set ((T:Selected V (t+1))→Fin (2*k+1)→Fin N→T.1→Fin 1→Bool) :=
    Function.eval A ⁻¹' event A
  letI pprob (A : Selected V (t+1)) : IsProbabilityMeasure (read ν g.inc A.1 1) := by unfold read;infer_instance
  letI blocks (A:Selected V (t+1)) : IsProbabilityMeasure (block A) := by dsimp [block];infer_instance
  letI sessions (A:Selected V (t+1)) : IsProbabilityMeasure (session A) := by dsimp [session];infer_instance
  have tail (A:Selected V (t+1)) : (Measure.pi session).real (bad A)≤reach := by
    have hp:=measurePreserving_eval session A
    have he : (Measure.pi session).real (bad A)=(session A).real (event A) := by
      change (Measure.pi session).real (Function.eval A ⁻¹' event A)=_
      rw [←map_measureReal_apply hp.measurable (Set.toFinite _).measurableSet,hp.map_eq]
    rw [he]
    apply middle_risk (block A) (sampleMean moment) (graphMoment ν g.inc A.1) u k
    · exact (Set.toFinite _).measurableSet
    · exact (one_block_tail ν g A.1 hN hu).trans budget
  have inc : {w|∃ K:Finset V,K.Nonempty ∧ output D (t+1) ν u (stat w) K≠multiplicity g.inc K}⊆⋃ A,bad A := by
    rintro w ⟨K,hK,hn⟩;by_contra hh;apply hn
    apply cap_decoder_any ν H cal ha hb hab t ad g (stat w) _ K hK
    intro A;exact lt_of_not_ge (fun h=>hh (Set.mem_iUnion.mpr ⟨A,h⟩))
  calc
    _ ≤ (Measure.pi session).real (⋃ A,bad A) := measureReal_mono inc
    _ ≤ ∑ A, (Measure.pi session).real (bad A) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Selected V (t+1),reach := Finset.sum_le_sum (fun A _=>tail A)
    _ = _ := by simp [reach]

/-- Explicit design inequalities; logs are natural and K ≥ 1. -/
theorem risk_design {K ε:ℝ} (hK:0<K) (hε:0<ε) (k:ℕ)
    (hk: (32/9:ℝ)*Real.log (K/ε) ≤ ((2*k+1:ℕ):ℝ)) :
    K*Real.exp (-9*((2*k+1:ℕ):ℝ)/32) ≤ ε := by
  have het : -9*((2*k+1:ℕ):ℝ)/32 ≤ -Real.log (K/ε) := by linarith
  calc
    _ ≤ K*Real.exp (-Real.log (K/ε)) := by gcongr
    _ = ε := by rw [Real.exp_neg,Real.exp_log (div_pos hK hε)];field_simp

#print axioms one_block_tail
#print axioms cap_logconfidence
#print axioms risk_design
end
end ARM05.Cap
