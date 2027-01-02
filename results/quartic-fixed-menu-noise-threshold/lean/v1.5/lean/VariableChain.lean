import QuarticStrip

namespace QStrip.Variable
noncomputable section
/-- Curved lower and upper Taylor bounds around the *same* physical endpoint
tangent. The drift −γx is kept affine, rather than paid as γ/x at both ends.
The line ℓ is the common sign established by QStrip.physical_common_sign. -/
theorem curved_harmonic {α β γ C p m k x y : ℝ}
    (hx : 0<x) (hxy : x≤y) (hc : 0≤C) (hp : 0≤p)
    (hxlo : -γ*x + β*x^2/2 - C*(x+p)*x^2 ≤ m*x+k)
    (hylo : -γ*y + β*y^2/2 - C*(y+p)*y^2 ≤ m*y+k)
    (hzhi : m*harmonic x y+k ≤ α*(harmonic x y)^2/2 +
            C*(harmonic x y + p)*(harmonic x y)^2) :
    β-4*α*x*y/(x+y)^2 ≤ 4*γ/(x+y) + 4*C*(y+p) := by
  have hy := hx.trans_le hxy
  have hs : 0<x+y := by linarith
  let z := harmonic x y
  obtain ⟨h1,h2⟩ := harmonic_mem hx hxy
  have hza : 0<z := hx.trans_le h1
  have ze : z*(x+y)=2*x*y := by dsimp [z,harmonic]; field_simp
  let ε := C*(y+p)
  have he : 0≤ε := mul_nonneg hc (add_nonneg hy.le hp)
  have X : (β-2*ε)*x^2/2 ≤ (m+γ)*x+k := by
    dsimp [ε]; nlinarith only [hxlo,mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hxy)) (sq_nonneg x)]
  have Y : (β-2*ε)*y^2/2 ≤ (m+γ)*y+k := by dsimp [ε]; linarith only [hylo]
  have Z : (m+γ)*z+k ≤ (α+2*ε+2*γ/z)*z^2/2 := by
    have idZ : (α+2*ε+2*γ/z)*z^2/2 = α*z^2/2 + ε*z^2+γ*z := by field_simp <;> ring
    rw [idZ]; dsimp only [ε]; change m*z+k ≤ _ at hzhi
    nlinarith only [hzhi,mul_nonneg (mul_nonneg hc (sub_nonneg.mpr h2)) (sq_nonneg z)]
  have raw := harmonic_obstruction hx hy X Y Z
  have gz : (2*γ/z)*x*y = γ*(x+y) := by
    field_simp; nlinarith only [congrArg (fun w : ℝ => γ*w) ze]
  have raw' : (β-2*ε)*(x+y)^2 ≤ 4*α*x*y + 8*ε*x*y + 4*γ*(x+y) := by
    nlinarith only [raw,gz]
  have eps := mul_nonneg he (sq_nonneg (y-x))
  have den : 0<(x+y)^2 := sq_pos_of_pos hs
  apply (le_of_sub_nonpos ?_)
  field_simp [hs.ne',den.ne']
  nlinarith only [raw',eps]

/-- Integrating factor for the discrete log-step error. Its total change is
bounded by the final spatial scale and the initial inverse scale, not N. -/
def potential (a g x : ℝ) := x - a*g/x

theorem one_budget {a g x y : ℝ} (ha : 1<a) (hg : 0≤g)
    (hx : 0<x) (hstep : a*x≤y) :
    (a-1)*(x+g/x) ≤ potential a g y - potential a g x := by
  have hap : 0<a := by linarith
  have hy : 0<y := (mul_pos hap hx).trans_le hstep
  have h : g/y*a ≤ g/x := by
    field_simp [hx.ne',hy.ne']; nlinarith only [mul_nonneg hg (sub_nonneg.mpr hstep)]
  dsimp [potential]; simp only [mul_div_assoc]; rw [mul_comm (g/y) a] at h; linarith only [hstep,h]

/-- Absolute cumulative defect compared to the nominal log q for a genuinely
variable-ratio expanding chain, given the two-sided one-step defect. -/
theorem telescoped {a q g B : ℝ} (ha : 1<a) (hg : 0≤g) (hB : 0≤B)
    (x : ℕ → ℝ) (n : ℕ) (hpos : ∀ i≤n, 0<x i)
    (hexp : ∀ i<n, a*x i ≤ x (i+1))
    (hlog : ∀ i<n, |Real.log (x (i+1)) - Real.log (x i) - Real.log q|
                    ≤ B*(x i+g/(x i))) :
    (a-1)*|Real.log (x n)-Real.log (x 0)-(n:ℝ)*Real.log q|
      ≤ B*(potential a g (x n) - potential a g (x 0)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := ih (fun i hi => hpos i (Nat.le_trans hi (Nat.le_succ n)))
                  (fun i hi => hexp i (Nat.lt_trans hi (Nat.lt_succ_self n)))
                  (fun i hi => hlog i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    have hstep := hlog n (Nat.lt_succ_self n)
    have hbudget := one_budget ha hg (hpos n (Nat.le_succ n)) (hexp n (Nat.lt_succ_self n))
    have ha0 := sub_nonneg.mpr ha.le
    have add := abs_add_le (Real.log (x (n+1))-Real.log (x n)-Real.log q)
                    (Real.log (x n)-Real.log (x 0)-(n:ℝ)*Real.log q)
    rw [Nat.cast_succ]
    have idL : Real.log (x (n + 1)) - Real.log (x 0) - ((n:ℝ)+1)*Real.log q =
      (Real.log (x (n+1))-Real.log (x n)-Real.log q) +
      (Real.log (x n)-Real.log (x 0)-(n:ℝ)*Real.log q) := by ring
    rw [idL]
    linarith only [hn,mul_le_mul_of_nonneg_left add ha0,
      mul_le_mul_of_nonneg_left hstep ha0,mul_le_mul_of_nonneg_left hbudget hB]

/-- Uniform endpoint budget for the sharp-count argument. Independent of n and
γ for 0<γ≤x₀≤…≤xₙ≤1 and p≤Kγ. No claim that a physical cover/packing with the
postulated one-step defects already exists. -/
theorem uniform_log_residual {a q γ p K B : ℝ} (ha : 1<a) (hg : 0<γ)
    (hp : 0≤p) (hK : p≤K*γ) (hB : 0≤B)
    (x : ℕ → ℝ) (n : ℕ) (hx0 : γ≤x 0) (hpos : ∀ i≤n, 0<x i ∧ x i≤1)
    (hexp : ∀ i<n, a*x i ≤ x (i+1))
    (hlog : ∀ i<n, |Real.log (x (i+1)) - Real.log (x i) - Real.log q|
                    ≤ B*(x i+p+γ/(x i))) :
    |Real.log ((x n)/(x 0))-(n:ℝ)*Real.log q| ≤ B*(1+a*(1+K))/(a-1) := by
  have ha0 : 0<a := by linarith
  have hK0 : 0≤K := nonneg_of_mul_nonneg_left (hp.trans hK) hg
  have u0 := (hpos 0 (Nat.zero_le _)).1
  obtain ⟨un,ule⟩ := hpos n le_rfl
  have sum := telescoped (g:=γ+p) (q:=q) ha (add_nonneg hg.le hp) hB x n
      (fun i hi => (hpos i hi).1) hexp (fun i hi => by
        obtain ⟨hx,h1⟩ := hpos i (Nat.le_of_lt hi)
        apply (hlog i hi).trans; apply mul_le_mul_of_nonneg_left _ hB
        have hpp : p ≤ p/x i := (le_div_iff₀ hx).2 (by nlinarith only [mul_nonneg hp (sub_nonneg.mpr h1)])
        rw [add_div]; linarith only [hpp])
  have small : (γ+p)/(x 0) ≤ 1+K := by
    apply (div_le_iff₀ u0).2
    nlinarith only [hK,hx0,mul_nonneg hK0 (sub_nonneg.mpr hx0)]
  have pos := div_nonneg (mul_nonneg ha0.le (add_nonneg hg.le hp)) un.le
  have pot : potential a (γ+p) (x n)-potential a (γ+p) (x 0) ≤ 1+a*(1+K) := by
    unfold potential
    have small_ := mul_le_mul_of_nonneg_left small ha0.le
    rw [← mul_div_assoc] at small_
    linarith only [small_, pos, ule, u0]
  rw [Real.log_div un.ne' u0.ne']
  apply (le_div_iff₀ (sub_pos.mpr ha)).2
  linarith only [sum,mul_le_mul_of_nonneg_left pot hB]
end
end QStrip.Variable
