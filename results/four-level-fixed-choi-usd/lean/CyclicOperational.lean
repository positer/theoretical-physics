import Cyclic
import TensorInput
namespace Nielsen.CyclicOperational
open Matrix Finset Nielsen.Discriminate Nielsen.Operational Nielsen.TensorInput Nielsen.Cyclic Nielsen.Flat
open scoped Matrix ComplexOrder
variable {α : Type*} [Fintype α] [DecidableEq α]
noncomputable def value (z:ℂ) (three:Bool) (a:E) := (ev root z (star z) three a).re
noncomputable def minimum (z:ℂ) (three:Bool) :=
 (Finset.univ.image (value z three)).min' (Finset.univ_nonempty.image _)
theorem minimum_attained (z:ℂ) (t:Bool) :
 ∃ a:E, (value z t a)=minimum z t ∧ ∀ b, minimum z t ≤ value z t b := by
  classical
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp (Finset.min'_mem _ (Finset.univ_nonempty.image (value z t)))
  exact ⟨a,ha,fun b => Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
theorem for_gram (Q : Matrix α E ℂ) (z:ℂ) (t:Bool)
   (G : Qᴴ*Q=Matrix.of (B z (star z) t)) (hdet : IsUnit (Qᴴ*Q).det) :
   Achieves Q (fun _ => minimum z t) ∧
   ∀ p, Achieves Q p → (∑ i,p i)/6 ≤ minimum z t := by
  let A := Qᴴ*Q
  let vals:=value z t
  have hv (a:E) : (vals a:ℂ)=ev root z (star z) t a := ev_selfconj _ _ root_conj _ _
  have hm (i a:E) : ((Qᴴ*Q)*modes root) i a = v root i a * (vals a:ℂ) := by
    rw [G,hv]; exact column _ _ _ root_poly t a i
  have he : (Qᴴ*Q)*modes root = modes root * diagonal (fun a => (vals a:ℂ)) := by
    ext i a; rw [Matrix.mul_diagonal]; exact hm i a
  obtain ⟨a,ha,hl⟩ := minimum_attained z t
  have ea : (Qᴴ*Q)*ᵥ(modes root).col a=(minimum z t:ℂ) • (modes root).col a := by
    ext i; change ((Qᴴ*Q) * modes root) i a = (minimum z t:ℂ)*v root i a
    rw [hm,←ha]; ring
  have hu (i:E) : star ((modes root).col a i)*(modes root).col a i = 1 :=
    conjugate_unit _ root_poly root_conj _ _
  have zero : Achieves Q (fun _ => 0) := by
    apply (physical_iff Q _ (by simp) hdet).mpr
    simpa using Matrix.posSemidef_conjTranspose_mul_self Q
  have hq := equal_diag Q (minimum z t) _ ea hu hdet _ zero
  have hpos : 0 ≤ minimum z t := by norm_num [E] at hq; linarith
  have hr := psd_from_fourier (Qᴴ*Q) (modes root) vals (minimum z t) 6 (by norm_num)
    (by simpa using frame root root_poly root_conj) he hl
  obtain ⟨h1,h2⟩ := flat_optimal Q (minimum z t) _ ea hu hdet hpos hr
  refine ⟨h1,fun p hp => (div_le_iff₀ (by norm_num : (0:ℝ)<6)).mpr ?_⟩
  simpa [E] using h2 p hp
def pairs (T:Matrix α L ℂ) : Matrix (α×α) E ℂ := fun x k => T x.1 (first k)*T x.2 (second k)
def triples (T:Matrix α L ℂ) : Matrix ((α×α)×α) E ℂ := append (pairs T) T m
theorem pair_inj : Function.Injective (fun i:E => (first i,second i)) := by decide
theorem pairs_exhaust : ∀ i j:L,i≠j → ∃! e:E, first e=i ∧ second e=j := by unfold ExistsUnique; decide
theorem triples_exhaust : ∀ i j k:L,i≠j → j≠k → i≠k → ∃! e:E, first e=i ∧ second e=j ∧ m e=k := by unfold ExistsUnique; decide
theorem distinct_slots : ∀ e:E, first e≠second e ∧ second e≠m e ∧ first e≠m e := by decide
theorem products (T:Matrix α L ℂ) (z:ℂ) (hg:Tᴴ*T=Matrix.of (g z (star z)))
   (hdt:IsUnit (Tᴴ*T).det) :
  (Achieves (pairs T) (fun _ => minimum z false) ∧
     ∀ p, Achieves (pairs T) p → (∑ i,p i)/6 ≤ minimum z false) ∧
  (Achieves (triples T) (fun _ => minimum z true) ∧
     ∀ p, Achieves (triples T) p → (∑ i,p i)/6 ≤ minimum z true) := by
  obtain ⟨R,hR,_⟩ := Nielsen.Measure.reciprocal T hdt
  let D : Matrix E (α×α) ℂ := fun i x => R (first i) x.1*R (second i) x.2
  have hD : D * pairs T=1 := two_dual T R hR first second pair_inj
  have gp : (pairs T)ᴴ*pairs T=Matrix.of (B z (star z) false) := by
    ext i j
    change ((pairs T)ᴴ*pairs T) i j = _
    rw [show ((pairs T)ᴴ*pairs T) i j = _ from factor_two T first second i j, hg]
    simp [B]
  have gt : (triples T)ᴴ*triples T=Matrix.of (B z (star z) true) := by
    ext i j
    rw [show ((triples T)ᴴ*triples T) i j = _ from append_factor (pairs T) T m i j, gp,hg]
    simp [B]
  constructor
  · exact for_gram _ _ _ gp (gram_unit_left (pairs T) D hD)
  · exact for_gram _ _ _ gt (gram_unit_left (triples T) (appendL D R m) (append_dual _ _ _ _ _ hD hR))
#print axioms for_gram
#print axioms products
end Nielsen.CyclicOperational
