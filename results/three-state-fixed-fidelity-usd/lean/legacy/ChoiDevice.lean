import Reversal
namespace Nielsen.ChoiDevice
open Matrix Finset Nielsen.Cyclic Nielsen.CyclicOperational
open scoped Matrix ComplexOrder
abbrev Dim (a b c : ℕ) := Fin a ⊕ (Fin b ⊕ Fin c)
def label {a b c:ℕ} : Dim a b c → L := Sum.elim (fun _=>0) (Sum.elim (fun _=>1) (fun _=>2))
noncomputable def multphase (j h:L) := f root j h
theorem phase_unit (j h:L) : star (multphase j h)*multphase j h = 1 := by
  have hw:=root_poly
  have hc : (starRingEnd ℂ) root = -1-root := root_conj
  fin_cases j <;> fin_cases h <;> simp [multphase,f,Matrix.cons_val,hc] <;> grind only
variable {τ:Type*} [Fintype τ] [DecidableEq τ]
/-- jth block and its qutrit-controlled diagonal unitary. -/
noncomputable def gate (lab:τ→L) (j:L) : Matrix τ τ ℂ := diagonal (fun a => multphase j (lab a))
noncomputable def control (lab:τ→L) : Matrix (L×τ) (L×τ) ℂ :=
  diagonal (fun a => multphase a.1 (lab a.2))
theorem unit_control (lab:τ→L) : (control lab)ᴴ * control lab=1 := by
  change (diagonal _)ᴴ * diagonal _=1
  rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  ext i j; by_cases e:i=j
  · subst j; simp; exact phase_unit _ _
  · simp [Matrix.diagonal_apply,e]
/-- Entries of D^j flattened onto output/input legs, divided by sqrt(dim).
This is vectorization with the normalized maximally entangled convention. -/
noncomputable def choi (lab:τ→L) : Matrix (τ×τ) L ℂ :=
  fun ab j => (gate lab j) ab.1 ab.2 / (Real.sqrt (Fintype.card τ :ℝ) :ℂ)
theorem unitaries (lab:τ→L) (j:L) : (gate lab j)ᴴ * gate lab j=1 := by
  change (diagonal _)ᴴ * diagonal _=1
  rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  ext i k; by_cases e:i=k
  · subst k; simp; exact phase_unit _ _
  · simp [diagonal_apply,e]
theorem trace_formula (lab:τ→L) (i j:L) :
  ((choi lab)ᴴ*choi lab) i j =
    (∑ x, star (multphase i (lab x))*multphase j (lab x)) / (Fintype.card τ:ℂ) := by
  let d:ℝ:=Fintype.card τ
  have hc : ((Real.sqrt d:ℝ):ℂ) * (Real.sqrt d:ℝ) = (Fintype.card τ:ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp [d]
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_div]
  apply sum_congr rfl; intro x _
  have hterm (y:τ) :
    ((choi lab)ᴴ i (x,y))*(choi lab (x,y) j) =
      if y=x then (star (multphase i (lab x))*multphase j (lab x))/(Fintype.card τ:ℂ) else 0 := by
    by_cases e:y=x
    · subst y
      simp [Matrix.conjTranspose_apply,choi,gate,div_mul_div_comm]
      exact congrArg (fun a:ℂ => _ / a) hc
    · simp [e,Ne.symm e,Matrix.conjTranspose_apply,choi,gate,Matrix.diagonal_apply]
  simp_rw [hterm]; simp
noncomputable def numerator (a b c:ℕ) (i j:L) : ℂ :=
  (a:ℂ)* (star (multphase i 0)*multphase j 0) +
  (b:ℂ)* (star (multphase i 1)*multphase j 1) +
  (c:ℂ)* (star (multphase i 2)*multphase j 2)
theorem recorded (a b c:ℕ) (i j:L) :
    ((choi (@label a b c))ᴴ*choi (@label a b c)) i j =
     numerator a b c i j / ((a:ℂ)+b+c) := by
  rw [trace_formula]; simp [Fintype.sum_sum_type,Dim,label,Fintype.card_sum,numerator,add_assoc]
noncomputable def zval (a b c:ℕ) : ℂ := ((a:ℂ)+b*root+c*(-1-root))/((a:ℂ)+b+c)
theorem gmat (a b c:ℕ) (hn:0<a+b+c) :
    (choi (@label a b c))ᴴ*choi (@label a b c)=Matrix.of (g (zval a b c) (star (zval a b c))) := by
  have hc : (starRingEnd ℂ) root = -1-root := root_conj
  have hw := root_poly
  have hnat : a+b+c≠0 := Nat.ne_of_gt hn
  have d : (a:ℂ)+b+c≠0 := by exact_mod_cast hnat
  ext i j; rw [recorded]
  fin_cases i <;> fin_cases j <;>
    simp [g,zval,numerator,multphase,f,next,Matrix.cons_val,hc] <;> (try field_simp [d]) <;> grind only
theorem parentdet (a b c:ℕ) (hn:0<a+b+c) :
    ((choi (@label a b c))ᴴ*choi (@label a b c)).det = (27*a*b*c:ℂ)/((a:ℂ)+b+c)^3 := by
  have hc : (starRingEnd ℂ) root = -1-root := root_conj
  have hw := root_poly
  have hnat : a+b+c≠0 := Nat.ne_of_gt hn
  have d : (a:ℂ)+b+c≠0 := by exact_mod_cast hnat
  rw [gmat a b c hn,Matrix.det_fin_three]
  simp [g,zval,next,Matrix.cons_val,hc]
  field_simp [d]; grind only
theorem gate_power (lab:τ→L) (j:L) : gate lab j = gate lab 1 ^ j.val := by
  have hw := root_poly
  fin_cases j
  · ext x y; by_cases h:x=y
    · subst y; simp [gate,multphase,f,Matrix.cons_val]
      generalize lab x = h
      fin_cases h <;> rfl
    · simp [gate,Matrix.one_apply,h]
  · simp
  · change gate lab 2=gate lab 1^(2:ℕ)
    rw [pow_two]
    unfold gate; rw [Matrix.diagonal_mul_diagonal]
    ext x y; by_cases h:x=y
    · subst y; simp only [Matrix.diagonal_apply_eq]
      generalize lab x = l
      fin_cases l <;> simp [multphase,f,Matrix.cons_val] <;> grind only
    · simp [h]
set_option synthInstance.maxSize 4096 in
theorem all_devices (a b c:ℕ) (ha:0<a) (hb:0<b) (hc:0<c) :
  let T := choi (@label a b c)
  let z := zval a b c
  (Nielsen.Discriminate.Achieves (pairs T) (fun _ => minimum z false) ∧
    ∀ p,Nielsen.Discriminate.Achieves (pairs T) p → (∑ i,p i)/6≤minimum z false) ∧
  (Nielsen.Discriminate.Achieves (triples T) (fun _ => minimum z true) ∧
    ∀ p,Nielsen.Discriminate.Achieves (triples T) p → (∑ i,p i)/6≤minimum z true) := by
  apply products _ _ (gmat a b c (by omega))
  rw [parentdet a b c (by omega),isUnit_iff_ne_zero]
  have d : (a:ℂ)+b+c≠0 := by exact_mod_cast (by omega : a+b+c≠0)
  apply div_ne_zero _ (pow_ne_zero 3 d)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast ha.ne')) (by exact_mod_cast hb.ne')) (by exact_mod_cast hc.ne')
theorem rational_devices (p q:ℕ) (hp:0<p) (hq:2*p<q) :
  zval (q+2*p) (q-p) (q-p)=Nielsen.Reversal.branch false ((p:ℝ)/q) ∧
  zval (q+p) (q+p) (q-2*p)=Nielsen.Reversal.branch true ((p:ℝ)/q) := by
  have h1:p≤q := by omega
  have h2:2*p≤q := by omega
  have h3:(q:ℂ)≠0 := by exact_mod_cast (by omega : q≠0)
  have hw:=root_poly
  simp [zval,Nielsen.Reversal.branch,Nat.cast_sub h1,Nat.cast_sub h2]
  constructor <;> field_simp <;> grind only
#print axioms all_devices
#print axioms rational_devices
#print axioms gate_power
#print axioms gmat
#print axioms parentdet
#print axioms unit_control
#print axioms trace_formula
#print axioms recorded
end Nielsen.ChoiDevice
