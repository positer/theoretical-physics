import Std

/- Exact checks over Z[w]/(w²+w+1). Integers represent the numerators of
   normalized branch Gram entries; eigenvalues are scaled by d². -/
namespace Nielsen.Exact
abbrev Eis := Int × Int
def eta (n : Int) : Eis := (n,0)
def plus (a b : Eis) : Eis := (a.1+b.1,a.2+b.2)
def times (a b : Eis) : Eis := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1-a.2*b.2)
def conj (a : Eis) : Eis := (a.1-a.2,-a.2)
def omega (k : Nat) : Eis := match k%3 with | 0 => (1,0) | 1 => (0,1) | _ => (-1,-1)
def edge (p : Nat) : Nat × Nat :=
  let a := (p+1)%3; let b := (p+2)%3; if p<3 then (a,b) else (b,a)
def idx (a b : Nat) := (b+3-a)%3
def trace (m0 m1 m2 : Int) (a b : Nat) : Eis :=
  let k := idx a b
  plus (eta m0) (plus (times (eta m1) (omega k)) (times (eta m2) (omega (2*k))))
def gram (x y z : Int) (p q : Nat) : Eis :=
  times (trace x y z (edge p).1 (edge q).1) (trace x y z (edge p).2 (edge q).2)
def mode (a p : Nat) : Eis :=
  times (eta (if a<3 || p<3 then 1 else -1)) (omega (a*p))
def sum (f : Nat → Eis) : Eis := ((List.range 6).map f).foldr plus (eta 0)
def cert (x y z : Int) (ev : List Int) : Bool :=
  ev.length == 6 && (List.range 6).all (fun a => (List.range 6).all (fun p =>
    sum (fun q => times (gram x y z p q) (mode a q)) == times (eta ev[a]!) (mode a p)))
def orth : Bool := (List.range 6).all (fun a => (List.range 6).all (fun b =>
  sum (fun q => times (conj (mode a q)) (mode b q)) == eta (if a=b then 6 else 0)))
def detG (x y z : Int) : Eis :=
  let d := eta (x+y+z)
  let u := trace x y z 0 1
  let u3 := times u (times u u)
  plus (plus (times d (times d d)) (times (eta (-3)) (times d (times u (conj u)))))
    (plus u3 (conj u3))
set_option maxRecDepth 120000
set_option maxHeartbeats 2000000
theorem modes_orthogonal : orth = true := by decide
theorem first_pair : cert 6 3 3 [243,108,108,81,162,162] = true := by decide
theorem second_pair : cert 5 5 2 [180,180,99,90,90,225] = true := by decide
theorem nonreal_pair : cert 3 2 1 [60,33,24,18,27,54] = true := by decide
theorem three_determinants :
    detG 6 3 3 = (1458,0) ∧ detG 5 5 2 = (1350,0) ∧ detG 3 2 1 = (162,0) := by decide
theorem nonreal_loop :
    let z := trace 3 2 1 0 1
    times z (times z z) = (3,6) ∧ conj (times z (times z z)) ≠ times z (times z z) := by decide
#print axioms modes_orthogonal
#print axioms first_pair
#print axioms second_pair
#print axioms nonreal_pair
#print axioms three_determinants
#print axioms nonreal_loop
end Nielsen.Exact
