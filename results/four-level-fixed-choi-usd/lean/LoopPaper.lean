import CyclicOperational
namespace Nielsen.LoopPaper
open Nielsen.Cyclic Nielsen.CyclicOperational Nielsen.Discriminate
variable {α : Type*} [Fintype α] [DecidableEq α]
def Tests (T : Matrix α L ℂ) (p₂ p₃:ℝ) : Prop :=
 (Achieves (pairs T) (fun _ => p₂) ∧ ∀ p,Achieves (pairs T) p → (∑ i,p i)/6≤p₂) ∧
 (Achieves (triples T) (fun _ => p₃) ∧ ∀ p,Achieves (triples T) p → (∑ i,p i)/6≤p₃)
end Nielsen.LoopPaper
