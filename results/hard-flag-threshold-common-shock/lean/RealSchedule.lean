import Operational
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace ARM05.Cap
noncomputable section
open Classical
variable {V : Type} [Fintype V] [DecidableEq V]
local instance : MeasurableSpace (List Bool) := ⊤

def askList : List V → Tree V 1
| [] => .done
| i::rest => .ask i 0 (askList rest) (askList rest)

theorem ask_depth (L:List V) : depth (askList L)=L.length := by
  induction L with
  | nil => rfl
  | cons i L ih => simp[depth,askList,ih]

theorem ask_result (L:List V) (w:V→Fin 1→Bool) :
    run (askList L) w=L.map (fun i=>w i 0) := by
  induction L with
  | nil => rfl
  | cons i L ih => cases hw:w i 0 <;> simp [run,askList,hw,ih]

def labels (A:Finset V) : List V :=
  List.ofFn (fun j:Fin (Fintype.card A)=>((Fintype.equivFin A).symm j:V))
def decode (A:Finset V) (s:List Bool) (i:A) (_r:Fin 1) : Bool :=
  s.getD ((Fintype.equivFin A) i).val false

/-- Each nonadaptive experiment in the upper estimator is literally a hard-cap
decision tree, with no measurements at any omitted label. -/
theorem chosen_depth (A:Finset V) : depth (askList (labels A))=A.card := by
  simp [ask_depth,labels]
theorem chosen_value (A:Finset V) (w:V→Fin 1→Bool) :
    decode A (run (askList (labels A)) w) = fun (i:A)=>w (i:V) := by
  funext i r; have hr:r=0:=Fin.eq_zero _
  subst r
  have hi : ((Fintype.equivFin A) i).val < A.card := by simpa using ((Fintype.equivFin A) i).isLt
  rw [ask_result];simp [decode,labels,List.map_ofFn,List.getD_eq_getElem?_getD,hi]

theorem chosen_pushforward {E:Type} [Fintype E] [DecidableEq E] (ν:Measure ARM05.MarginInterval)
    [IsProbabilityMeasure ν] (g:V→Finset E) (A:Finset V) :
    ((tape ν g 1).map (run (askList (labels A)))).map (decode A)=read ν g A 1 := by
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_finite _)]
  trans (tape ν g 1).map (fun w (i:A)=>w (i:V))
  · exact congrArg (fun f=>(tape ν g 1).map f) (funext (chosen_value A))
  · exact read_projection ν g A 1

#print axioms chosen_depth
#print axioms chosen_value
#print axioms chosen_pushforward
end
end ARM05.Cap
