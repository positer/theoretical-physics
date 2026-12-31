import QuadAlias
noncomputable section
namespace QuadLC
open PhaseLC RetainedLC SignedLC ClockLC PulseLC
theorem arg_cis_unbounded (t : ℝ) : cis (Complex.arg (cis t)) = cis t := by
  simpa [cis_norm,cis] using Complex.norm_mul_exp_arg_mul_I (cis t)

/-- For the actual observed two contrasts, three times the estimator is an
integer lift of the negative fine principal angle and strictly the nearest one. -/
theorem data_nearest (z : ℕ→ℂ) (y f c κ α : ℝ)
    (fine : stencil z 0 = cis (-3*y+f)) (coarse : stencil z 1 = cis (y+c))
    (margin : |y|≤Real.pi-κ) (hc : |c|≤16*α) (hκ : 16*α<κ)
    (joint : |f+3*c|≤36*α) (safe : 36*α<Real.pi) :
    (∃ k : ℤ, 3*readY z = -(stencil z 0).arg + k*(2*Real.pi)) ∧
    (∀ t, cis (-t)=stencil z 0 → t≠3*readY z →
     |3*readY z-3*(stencil z 1).arg| < |t-3*(stencil z 1).arg|) := by
  have dec := readY_eq _ y f c κ α fine coarse margin hc hκ joint safe
  have hco : (stencil z 1).arg = y+c := by
    rw [coarse]; apply arg_cis
    have ⟨a,b⟩ := abs_le.mp margin; have ⟨d,e⟩ := abs_le.mp hc
    constructor <;> linarith
  have sample : cis (-(3*readY z)) = stencil z 0 := by
    rw [dec,fine]; congr 1; ring
  have dist : |3*readY z-3*(stencil z 1).arg| < Real.pi := by
    rw [dec,hco, show 3*(y-f/3)-3*(y+c)=-(f+3*c) by ring,abs_neg]; exact lt_of_le_of_lt joint safe
  constructor
  · have id : cis (-(3*readY z))=cis (stencil z 0).arg := by
      rw [sample,fine,arg_cis_unbounded]
    obtain ⟨n,hn⟩ := (period_cis _).1 ((cis_same _ _).1 id)
    exact ⟨-n,by push_cast; linarith⟩
  · intro t ht hne
    obtain ⟨n,hn⟩ := (period_cis _).1 ((cis_same _ _).1 (ht.trans sample.symm))
    have nn : -n≠0 := by
      intro hz
      have aux : n=0 := by omega
      rw [aux] at hn
      norm_num at hn
      exact hne (by linarith)
    have id : t=3*readY z+(-n:ℤ)*(2*Real.pi) := by push_cast; linarith
    rw [id]; exact nearest_unique _ _ dist _ nn
end QuadLC
