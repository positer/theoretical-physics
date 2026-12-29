import Coupling
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace ARM05.Cap
noncomputable section
open Classical ARM05.Physical
variable {V E E' : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype E'] [DecidableEq E']

/-- A finite adaptive decision tree, including optional early stopping. A test
with repeated fresh reads uses successive distinct tape positions at each site;
the indistinguishability theorem is stronger and even allows index reuse. -/
inductive Tree (V : Type*) (R : ℕ) where
| done
| ask (i:V) (r:Fin R) (no yes : Tree V R)

variable {R : ℕ}
def run : Tree V R → (V → Fin R → Bool) → List Bool
| .done, _ => []
| .ask i r l h, w => if w i r then true::run h w else false::run l w

def sites : Tree V R → List Bool → Finset V
| .done, _ => ∅
| .ask _ _ _ _, [] => ∅
| .ask i _ l h, b::bs => insert i (sites (if b then h else l) bs)

theorem cylinder (T : Tree V R) (s : List Bool) (w v : V → Fin R → Bool)
    (h : ∀ i ∈ sites T s,w i=v i) : run T w=s ↔ run T v=s := by
  induction T generalizing s with
  | done => rfl
  | ask i r l u il iu =>
    cases s with
    | nil => simp only [run]; split <;> split <;> simp
    | cons b s =>
      have eqb := congrFun (h i (Finset.mem_insert_self _ _)) r
      cases b <;> cases hw : w i r <;> have hv := eqb.symm.trans hw <;>
        simp only [run,hw,hv,Bool.false_eq_true,ite_false,ite_true,List.cons.injEq,
          Bool.true_eq_false,not_false_eq_true,true_and,false_and]
      · exact il s (fun j hj => h j (Finset.mem_insert_of_mem (by simpa [sites] using hj)))
      · exact iu s (fun j hj => h j (Finset.mem_insert_of_mem (by simpa [sites] using hj)))

local instance : MeasurableSpace (List Bool) := ⊤
local instance : MeasurableSpace (List (List Bool)) := ⊤

abbrev tape (ν : Measure ARM05.MarginInterval) (g : V → Finset E) (R : ℕ) :=
  observed (Measure.pi (fun _ : E => ν)) R (graphY g) (graphY_range g) (graphY_meas g)

theorem tree_law (ν : Measure ARM05.MarginInterval) [IsProbabilityMeasure ν]
    (g : V → Finset E) (g' : V → Finset E') (B : ℕ) (T : Tree V R)
    (cap : ∀ s, (sites T s).card ≤ B)
    (same : ∀ A : Finset V,A.card≤B → read ν g A R=read ν g' A R) :
    (tape ν g R).map (run T)=(tape ν g' R).map (run T) := by
  apply Measure.ext_of_singleton; intro s
  let A := sites T s
  let proj := fun (w:V→Fin R→Bool) (i:A) => w (i:V)
  let fill := fun (v:A→Fin R→Bool) (i:V) => if h:i∈A then v ⟨i,h⟩ else fun _=>false
  let event := {v : A→Fin R→Bool | run T (fill v)=s}
  have he : run T ⁻¹' {s} = proj ⁻¹' event := by
    ext w; change run T w=s ↔ run T (fill (proj w))=s
    apply cylinder; intro i hi; simp [fill,proj,show i∈A from hi]
  rw [Measure.map_apply (measurable_of_finite _) (MeasurableSet.singleton _),
      Measure.map_apply (measurable_of_finite _) (MeasurableSet.singleton _),he,
      ←Measure.map_apply (measurable_of_finite proj) (Set.toFinite event).measurableSet,
      ←Measure.map_apply (measurable_of_finite proj) (Set.toFinite event).measurableSet]
  change (Measure.map _ _ ) event = (Measure.map _ _) event
  have eqp : (tape ν g R).map proj=(tape ν g' R).map proj :=
    (read_projection ν g A R).trans ((same A (cap s)).trans (read_projection ν g' A R).symm)
  exact congrArg (fun μ : Measure _ => μ event) eqp

/-- A new common latent vector is drawn for each snapshot. The next entire
within-snapshot decision tree is allowed to depend on the whole past transcript. -/
def many (μ : Measure (V→Fin R→Bool)) (policy : List (List Bool) → Tree V R) :
    ℕ → List (List Bool) → Measure (List (List Bool))
| 0,h => Measure.dirac h
| n+1,h => ((μ.map (run (policy h))).bind fun s => many μ policy n (s::h))

theorem histories_congr (μ μ' : Measure (V→Fin R→Bool)) (policy : List (List Bool) → Tree V R)
    (ht : ∀ h, μ.map (run (policy h)) = μ'.map (run (policy h))) :
    ∀ N h, many μ policy N h = many μ' policy N h := by
  intro N; induction N with
  | zero => intro h; rfl
  | succ n ih =>
    intro h
    change (μ.map (run (policy h))).bind (fun s=>many μ policy n (s::h)) =
           (μ'.map (run (policy h))).bind (fun s=>many μ' policy n (s::h))
    exact congrArg₂ Measure.bind (ht h) (funext (fun s=>ih (s::h)))

theorem histories_prob (μ:Measure (V→Fin R→Bool)) [IsProbabilityMeasure μ]
    (policy : List (List Bool)→Tree V R) (N : ℕ) (h:List (List Bool)) :
    IsProbabilityMeasure (many μ policy N h) := by
  induction N generalizing h with
  | zero => dsimp [many]; infer_instance
  | succ n ih =>
    refine ⟨?_⟩
    change ((μ.map (run (policy h))).bind (fun s=>many μ policy n (s::h))) Set.univ = 1
    rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]
    have one (s:List Bool) : many μ policy n (s::h) Set.univ=1 := (ih (s::h)).measure_univ
    simp only [one,lintegral_const,measure_univ,mul_one]

theorem many_law (ν : Measure ARM05.MarginInterval) [IsProbabilityMeasure ν]
    (g : V → Finset E) (g' : V → Finset E') (B : ℕ) (policy : List (List Bool) → Tree V R)
    (cap : ∀ h s, (sites (policy h) s).card ≤ B)
    (same : ∀ A : Finset V,A.card≤B → read ν g A R=read ν g' A R)
    (N : ℕ) (h : List (List Bool)) :
    many (tape ν g R) policy N h = many (tape ν g' R) policy N h := by
  exact histories_congr (tape ν g R) (tape ν g' R) policy
    (fun h => tree_law ν g g' B (policy h) (cap h) same) N h

/-- Independent protocol randomness is an outer mixture, not a new observation
of the hidden shock field. Equal conditional history laws remain identical. -/
theorem seed_law {S : Type*} [MeasurableSpace S] (ρ : Measure S)
    (ν : Measure ARM05.MarginInterval) [IsProbabilityMeasure ν]
    (g : V → Finset E) (g' : V → Finset E') (B : ℕ) (policy : S → List (List Bool) → Tree V R)
    (cap : ∀ x h s, (sites (policy x h) s).card ≤ B)
    (same : ∀ A : Finset V,A.card≤B → read ν g A R=read ν g' A R)
    (N : ℕ) (h : List (List Bool)) :
    (ρ.bind fun x => many (tape ν g R) (policy x) N h) =
      (ρ.bind fun x => many (tape ν g' R) (policy x) N h) := by
  apply congrArg (fun f => ρ.bind f); funext x; exact many_law ν g g' B (policy x) (cap x) same N h

#print axioms cylinder
#print axioms tree_law
#print axioms many_law
#print axioms seed_law
end
end ARM05.Cap
