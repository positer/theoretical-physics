import SwitchClass
noncomputable section
namespace SwitchLC
open QuadLC PhaseLC
/-- Lift equations use actual observed contrast angles, not oracle angles. -/
def Lift (n : Bool) (z : Obs) (a b : ℝ) :=
  (∃ k : ℤ,a=aa z+k*(2*Real.pi)) ∧ (∃ k : ℤ,b=bb z+k*(2*Real.pi)) ∧
  (if n then 5*a+3*b else a+3*b) =
    pr (if n then 5*aa z+3*bb z else aa z+3*bb z)
def liftValue (n : Bool) (a b : ℝ) := if n then -(a+3*b)/24 else -(3*a+b)/16

theorem selected_lifts (n : Bool) (z : Obs) :
    ∃ a b, Lift n z a b ∧ liftValue n a b = (if n then newD z else oldD z) := by
  cases n
  · obtain ⟨k,h⟩ := principal_lift (aa z+3*bb z)
    refine ⟨aa z+k*(2*Real.pi),bb z,⟨⟨k,rfl⟩,⟨0,by simp⟩,?_⟩,?_⟩
    · simp; linarith
    · simp [liftValue,oldD]; linarith
  · obtain ⟨k,h⟩ := principal_lift (5*aa z+3*bb z)
    refine ⟨aa z-k*(2*Real.pi),bb z+2*k*(2*Real.pi),
      ⟨⟨-k,by push_cast; ring⟩,⟨2*k,by push_cast; ring⟩,?_⟩,?_⟩
    · simp; linarith
    · simp [liftValue,newD]; linarith

theorem any_lift (n : Bool) (z : Obs) {a b a' b' : ℝ}
    (h : Lift n z a b) (h' : Lift n z a' b') :
    ∃ k : ℤ, liftValue n a b-liftValue n a' b'=k*Real.pi := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,s⟩ := h
  obtain ⟨⟨i',hi'⟩,⟨j',hj'⟩,s'⟩ := h'
  cases n
  · have lin : a+3*b=a'+3*b' := s.trans s'.symm
    refine ⟨j-j',?_⟩; simp only [liftValue,Bool.false_eq_true,ite_false]; push_cast
    linarith only [lin,hj,hj']
  · have lin : 5*a+3*b=5*a'+3*b' := s.trans s'.symm
    have iz : (5*(i-i')+3*(j-j'):ℤ)=0 := by
      have m : (((5*(i-i')+3*(j-j'):ℤ):ℝ))*Real.pi=0 := by
        push_cast; linarith only [hi,hi',hj,hj',lin]
      exact_mod_cast (mul_eq_zero.mp m).resolve_right Real.pi_ne_zero
    let t := (j-j')/5
    have h5 : j-j'=5*t := by dsimp [t]; omega
    refine ⟨-t,?_⟩
    have hrr : (j:ℝ)-j'=5*(t:ℝ) := by exact_mod_cast h5
    have hh := congrArg (fun x : ℝ => x * Real.pi) hrr
    simp only [liftValue,ite_true]; push_cast
    linarith only [hi,hi',hj,hj',lin,hh]

theorem minimax (n : Bool) (ρ : ℝ) (h : 0≤ρ) (s : (if n then 30 else 18)*ρ<Real.pi) :
    IsLeast {r | Can n ρ r} (amp n ρ) :=
  ⟨(exact_small n ρ _ h s).2 le_rfl,fun r hr => (exact_small n ρ r h s).1 hr⟩
end SwitchLC
