import Decoder
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Ring.Real
open SACQ SACQHardware SACQChord SACQActual SACQDecoder
noncomputable section
namespace SACQGate

theorem obsStrict (B A a b : ℝ) (hA : 0≤A) (bpos : 3*A/2<B)
    (lo : L≤a) (ab : a<b) : obs B A (tau Z a)<obs B A (tau Z b) := by
  have ap : 0<a := lt_of_lt_of_le (by norm_num [L]) lo
  have bp := ap.trans ab
  have lg : 1/a≤21/8 := by apply (div_le_iff₀ ap).mpr; unfold L at lo; linarith
  have order := one_div_lt_one_div_of_lt ap ab
  have tl : -(3/4:ℝ)≤tau Z a := by unfold tau Z; linarith
  have o : tau Z a<tau Z b := by unfold tau; linarith
  have w:= mul_le_mul_of_nonneg_left (by linarith : -(3/2:ℝ)≤tau Z a+tau Z b) hA
  have pos : 0<B+A*(tau Z a+tau Z b) := by linarith only [bpos,w]
  have delta : obs B A (tau Z b)-obs B A (tau Z a)
      =(tau Z b-tau Z a)*(B+A*(tau Z a+tau Z b))/4 := by unfold obs; ring
  apply sub_pos.mp; rw [delta]; exact div_pos (mul_pos (sub_pos.mpr o) pos) (by norm_num)

theorem edgeStrict (B A p k : ℝ) (hA : 0≤A) (bpos : 3*A/2<B)
    (p0 : 0≤p) (pk : p<k) (top : k≤H-L) : edge B A p < edge B A k := by
  have a:=obsStrict B A (L+p) (L+k) hA bpos (by linarith) (by linarith)
  have b:=obsStrict B A (H-k) (H-p) hA bpos (by linarith) (by linarith)
  have h₁ : gap Z B A p L<gap Z B A k L := by unfold gap; linarith only [a]
  have h₂ : gap Z B A p (H-p)<gap Z B A k (H-k) := by
    unfold gap; rw [sub_add_cancel,sub_add_cancel]; linarith only [b]
  unfold edge
  exact lt_min ((min_le_left _ _).trans_lt h₁) ((min_le_right _ _).trans_lt h₂)

theorem edgeContinuous (B A p : ℝ) (p0 : 0≤p) (p1 : p≤H-L) :
    ContinuousAt (edge B A) p := by
  have l : 0<L := by norm_num [L]
  have h : 0<H := by norm_num [H]
  have lp : L+p≠0 := by linarith
  have hp : H-p≠0 := by linarith
  have ac : H-p+p≠0 := by linarith
  let f : ℝ → ℝ := fun y => obs B A (tau Z y)
  have fcont (w : ℝ) (hw : w≠0) : ContinuousAt f w := by
    have a : ContinuousAt (fun y : ℝ => (1:ℝ)/y) w :=
      continuousAt_const.div continuousAt_id hw
    have b : ContinuousAt (fun y : ℝ => Z-1/y) w := continuousAt_const.sub a
    exact ((continuousAt_const.mul b).add (continuousAt_const.mul (b.pow 2))).div_const 4
  change ContinuousAt (fun k : ℝ => min (f (L+k)-f L) (f (H-k+k)-f (H-k))) p
  simp only [sub_add_cancel]
  have a : ContinuousAt (fun k : ℝ => f (L+k)) p :=
    (fcont _ lp).comp (continuousAt_const.add continuousAt_id)
  have b : ContinuousAt (fun k : ℝ => f (H-k)) p :=
    (fcont _ hp).comp (continuousAt_const.sub continuousAt_id)
  exact (a.sub continuousAt_const).min (continuousAt_const.sub b)

/-- One scalar comparison, at precisely 32r, is necessary and sufficient
    for this fixed quartic and any real estimator. No worst-case pair or
    unknown width remains in the criterion. Interior target radii only. -/
theorem singleWidth (c d e B A ε r : ℝ) (hε : 0≤ε) (rp : 0<r)
    (rt : 32*r<H-L) (hA : 0≤A) (bpos : 3*A/2<B) :
    (∃ f : ℝ→ℝ, ∀ m : Two, ok m → ∀ y : ℝ,
      |y-integral m (q c d e B A)|≤ε → |f y-holdout 2 m|≤r)
    ↔ 2*ε ≤ edge B A (32*r) := by
  rw [inverse c d e B A ε r hε rp.le hA bpos.le]
  constructor
  · intro feasible
    by_contra! bad
    let p:=32*r
    have p0 : 0≤p := by dsimp [p]; positivity
    change edge B A p<2*ε at bad
    have cont:= (Metric.continuousAt_iff.mp (edgeContinuous B A p p0 rt.le))
        (2*ε-edge B A p) (sub_pos.mpr bad)
    obtain ⟨δ,δp,small⟩:=cont
    let h:=min δ (H-L-p)/2
    have room : 0<H-L-p := sub_pos.mpr rt
    have hp : 0<h := by dsimp [h]; exact div_pos (lt_min δp room) (by norm_num)
    have hδ : h<δ := by
      have w:=min_le_left δ (H-L-p); dsimp [h]; linarith only [w,δp]
    have ht : h<H-L-p := by
      have w:=min_le_right δ (H-L-p); dsimp [h]; linarith only [w,room]
    have near : dist (p+h) p<δ := by rw [Real.dist_eq]; simpa [abs_of_pos hp] using hδ
    have clos:=small near
    rw [Real.dist_eq] at clos
    have upper:=(abs_lt.mp clos).2
    have big:=feasible (p+h) (by linarith only [p0,hp]) (by linarith only [ht])
      (by change p<p+h; linarith only [hp])
    linarith only [upper,big]
  · intro gate k hk h1 far
    exact gate.trans_lt (edgeStrict B A (32*r) k hA bpos (by positivity) far h1)

#print axioms obsStrict
#print axioms edgeStrict
#print axioms edgeContinuous
#print axioms singleWidth
end SACQGate

