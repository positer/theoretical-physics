import HardCap
import Quantile
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace ARM05.Cap
noncomputable section
open Classical ARM05.Physical ARM05.Rect
variable {V : Type} [Fintype V] [DecidableEq V]

private theorem empty_read (ν:Measure ARM05.MarginInterval) [IsProbabilityMeasure ν]
    {E E' : Type} [Fintype E] [Fintype E'] [DecidableEq E] [DecidableEq E']
    (g:V→Finset E) (g':V→Finset E') (R:ℕ) :
    read ν g ∅ R=read ν g' ∅ R := by
  apply Measure.ext_of_singleton; intro w
  have he : ({w} : Set ((∅:Finset V) → Fin R → Bool))=Set.univ := by
    apply Set.eq_univ_of_forall; intro x; apply Set.mem_singleton_iff.mpr; funext i; exact (Finset.notMem_empty (i:V) i.property).elim
  rw [he,measure_univ,measure_univ]

theorem zero_impossible (ν:Measure ARM05.MarginInterval) [IsProbabilityMeasure ν]
    (D:ℕ) (hd:0<D) (i:V) : ¬Ident ν V 0 D := by
  let g : V→Finset (Fin 0) := fun _=>∅
  let g' : V→Finset Unit := fun j=> if j=i then {()} else ∅
  intro h
  have he := h g g' (fun e=>Fin.elim0 e) (fun e=>⟨i,by simp [g']⟩)
    (fun _=>by simp [g]) (fun j=>by dsimp [g']; split <;> simp <;> omega)
    (fun A ha=>by have hA : A=∅ := Finset.card_eq_zero.mp (by omega); subst A; exact empty_read ν g g' 1)
    {i} (Finset.singleton_nonempty i)
  have hs : support g' () = {i} := by ext j; by_cases hj:j=i <;> simp [support,g',hj]
  simpa [multiplicity,g,hs] using he

/-- Complete positive-D, positive-n coverage threshold, including zero budget,
single-vertex systems, B≥n and exact powers of two. -/
theorem sharp_minimum (ν:Measure ARM05.MarginInterval) [IsProbabilityMeasure ν] (H:ℝ→ℝ)
    (cal:Calibration ν H) (B D:ℕ) (hd:0<D) (hn:0<Fintype.card V) :
    Ident ν V B D ↔ min (Fintype.card V) (Nat.log 2 D+2) ≤ B := by
  by_cases full : Fintype.card V ≤ B
  · exact ⟨fun _=>(min_le_left _ _).trans full,fun _=>all_sites ν H cal B D full⟩
  cases B with
  | zero =>
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp hn
    simp [zero_impossible ν D hd i]; omega
  | succ t =>
    rw [hard_threshold ν H cal t D (by omega),←Nat.log_lt_iff_lt_pow (by decide : 1<2) hd.ne']
    omega

theorem sharp_power {γ:ℝ} (hγ:0<γ) (B D:ℕ) (hd:0<D) (hn:0<Fintype.card V) :
    Ident (powerLaw γ) V B D ↔ min (Fintype.card V) (Nat.log 2 D+2) ≤ B := by
  letI : Fact (0<γ) := ⟨hγ⟩
  exact sharp_minimum (powerLaw γ) (powerH γ) (actual_power_calibration hγ) B D hd hn

#print axioms zero_impossible
#print axioms sharp_minimum
#print axioms sharp_power
end
end ARM05.Cap
