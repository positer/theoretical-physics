import PhaseInvariants
namespace Nielsen.PhaseMain
open Nielsen.PhaseOrder Nielsen.PhaseSpectrum Nielsen.Cyclic
theorem interior_iff {r:ℝ} (hr:0<r) (p:Pt r) :
 lo r<p.D ∧ p.D<hi r ↔ p.a<p.b ∧ p.b<p.c := by
 constructor
 · exact fun h=>simple hr p h.1 h.2
 · rintro ⟨a,b⟩
   obtain ⟨loD,hiD⟩:=encloses hr.le p
   constructor
   · apply lt_of_le_of_ne loD;intro e
     have h:left r hr.le=p:=extOfD hr.le ((extremes hr.le).1.trans e)
     rw [←h] at b;exact (lt_irrefl _) b
   · apply lt_of_le_of_ne hiD;intro e
     have h:p=right r hr.le:=extOfD hr.le (e.trans (extremes hr.le).2.1.symm)
     rw [h] at a;exact (lt_irrefl _) a
theorem genuineRange {r:ℝ} (hr:0<r) (p:Pt r):
 ((edge p.a p.b p.c)^3).im≠0 ↔ lo r<p.D ∧ p.D<hi r := by
 rw [interior_iff hr p];constructor
 · intro h
   rw [loopImag] at h
   exact ⟨lt_of_le_of_ne p.ab (fun e=>h (by rw [e];ring)),lt_of_le_of_ne p.bc (fun e=>h (by rw [e];ring))⟩
 · exact fun h=>loop_nonreal _ _ _ h.1 h.2
theorem rangesLow {r d:ℝ} (hr:0<r) (h:r<1/2) :
 (∃ p:Pt r,0<p.a ∧ p.D=d) ↔ lo r≤d ∧ d≤hi r := by
 rw [domain hr (by linarith)]
 have L:0<lo r:=by unfold lo;exact mul_pos (by linarith) (sq_pos_of_pos (by linarith))
 exact ⟨fun p=>⟨p.1,p.2.1⟩,fun p=>⟨p.1,p.2,L.trans_le p.1⟩⟩
theorem rangesHigh {r d:ℝ} (hr:1/2≤r) (h:r<1) :
 (∃ p:Pt r,0<p.a ∧ p.D=d) ↔ 0<d ∧ d≤hi r := by
 rw [domain (by linarith) h]
 have L:lo r≤0:=by unfold lo;exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
 exact ⟨fun p=>⟨p.2.2,p.2.1⟩,fun p=>⟨L.trans p.1.le,p.2,p.1⟩⟩
end Nielsen.PhaseMain
