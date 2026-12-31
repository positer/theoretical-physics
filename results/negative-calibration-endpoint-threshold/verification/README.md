# Proof map — version 1.0

All statements refer to the frozen Lean proof, without alterations to its theorem bodies.
The manuscript's notation p=λ/2 translates to the Lean real nuisance `l` (λ), interval [0,1/3].

| Manuscript statement | Actual Lean declaration(s) | Source file(s) |
|---|---|---|
| Eight-cell law (1), normalization and positivity | `M0031.joint`, `M0031.P`, `M0031.Q`, `M0031.sum_p`, `M0031.sum_q`, `M0031.density_valid`, `UniformTag.law_entry` | Actual.lean, Triple.lean |
| Full target-word law | `UniformTag.W`, `UniformTag.weight`, `UniformTag.law`, `UniformTag.weight_sum` | Words.lean, Triple.lean |
| Sign-stable off E; 12-word signed event | `UniformTag.hit`, `UniformTag.patterns_card`, `UniformTag.full_atom`, `UniformTag.size3`, `UniformTag.sign_small`, `UniformTag.off_event`, `CalLaw.gap_c` | Triple.lean, Oracle.lean, Det.lean, Small.lean, Exact.lean, CalRule.lean |
| Exact event-loss reduction / oracle error | `UniformTag.regret_eq`, `UniformTag.loss_nonneg`, `CalLaw.calE`, `CalLaw.jointP`, `CalLaw.jointQ`, `CalLaw.jreg`, `CalLaw.admissible`, `CalLaw.factor`, `CalLaw.oracle`, `CalLaw.conditional_reg` | Oracle.lean, CalLaw.lean, CalRule.lean |
| Theorem 1 lower bound for every m | `CalLaw.lower` | CalLaw.lean |
| Theorem 1 explicit attaining rule | `CalLaw.rule`, `CalLaw.rule_valid`, `CalLaw.rate`, `CalLaw.actual_reg`, `CalLaw.certificates`, `CalLaw.upper` | CalRule.lean, CalBern0.lean through CalBern7.lean, CalExact.lean |
| Theorem 1 quantified minimax characterization, exact excess-error constant | `CalLaw.minimax`, `CalLaw.exact_error`, `CalLaw.excess`, `CalLaw.first_calibration` | CalExact.lean |
| Theorem 2 bound for every m and arbitrary randomized full-word rule | `CalLaw.pair`, `CalLaw.twoBound`, `CalLaw.all_lower` | CalBeyond.lean |
| Theorem 2 strict improvement for all m≥8 | `CalLaw.reciprocal`, `CalLaw.krecip`, `CalLaw.strict_after_seven`, `CalLaw.nonsharp` | CalBeyond.lean |

The paper's B_m corresponds to `CalLaw.K m`; L_m corresponds to `CalLaw.twoBound m`. Theorems `CalLaw.minimax` and `CalLaw.exact_error` explicitly express both sides of the minimax optimum: existence of a rule giving a uniform upper bound plus universal quantification over all admissible rules giving a witness parameter for the lower bound.

For the strict case, `CalLaw.all_lower` proves an inequality against the maximum of the regrets at λ=1/500 and λ=1/3 for every m and every allowed rule. `CalLaw.strict_after_seven` proves K_m < L_m for every natural m with m≥8. Their conjunction therefore gives strict separation at the infimum, not merely pointwise nonattainment of K_m. No compactness assumption is needed for this strict conclusion.

Proof routes: the manuscript upper bound uses monotonicity and concavity of two explicit polynomials; the Lean upper bound uses the directly verified rational Bernstein expansions in `CalBern0.lean`–`CalBern7.lean`. The manuscript lower bound compares two control-word laws by their pointwise likelihood ratio; `CalLaw.pair` establishes the same linear inequality by induction on the true ordered control word, and `CalLaw.all_lower` converts it to the max-regret bound. These routes prove the same numerical statements, not separate stronger theorems.

The replay uses Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; use the supplied pinned dependency manifest and portable replay script. Do not use a different Mathlib revision as evidence of the fixed replay. `ProofAudit.lean` runs `#print axioms` over the named declarations. Only `propext`, `Classical.choice`, `Quot.sound` are allowed. The mathematical claim is the exact finite specified model; no actual results for arbitrary unknown-sensitivity models, asymptotic regimes, or geometry are included.

## Clean replay

Use Lean 4.36.0 and a fixed Mathlib checkout:

```sh
git clone https://github.com/leanprover-community/mathlib4.git mathlib4
git -C mathlib4 checkout --detach fc4f59e577feb1a4956671bc04ac18aaaf8cd842
(cd mathlib4 && lake exe cache get Mathlib.Algebra.BigOperators.Group.Finset.Pi Mathlib.Analysis.Real.Sqrt Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Data.Nat.Choose.Basic)
bash verification/replay.sh /absolute/path/to/mathlib4
sha256sum -c verification/SHA256SUMS
```

Run the final two commands from this result directory. The external Mathlib manifest is a lock snapshot, not a standalone Lake manifest. The portable runner copies only the 22 Lean source units into a fresh temporary directory and checks each exit code and all 214 names in the final axiom audit. The source is byte-for-byte the cold-replayed source; the original successful execution receipt and audit are included as cloud-replay.log and ProofAudit.log. The separately included exact rational enumeration is a diagnostic, not a substitute for the interval-wide proof.
