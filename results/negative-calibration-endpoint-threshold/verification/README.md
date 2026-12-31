# Proof map — version 1.1

All statements refer to the frozen Lean proof, without alterations to its theorem bodies.
The manuscript's notation p=λ/2 translates to the old Lean real nuisance `l` (λ), interval [0,1/3]. The new code uses p itself (`I = Icc 0 (1/6)`) and invokes the original joint regret as `jreg m (2*p)`. The new `qfun` is the probability of deciding Q (low-p side); the original target test is the probability of deciding P.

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
| All-control word expectation, count and randomized ramp | `AllCal.av`, `AllCal.rec_av`, `AllCal.cnt`, `AllCal.ramp`, `AllCal.ramp01`, `AllCal.ramp_low`, `AllCal.ramp_high` | AllNP.lean |
| Two-point likelihood comparison (NP lemma) | `AllCal.tilt`, `AllCal.ramp_ineq`, `AllCal.np` | AllNP.lean |
| Exact actual-word regret and reduction of any full-history rule | `AllCal.test`, `AllCal.lowRule`, `AllCal.admiss_test`, `AllCal.cond_dom`, `AllCal.jdom`, `AllCal.exact_reg`, `AllCal.universal_dom` | AllBridge.lean |
| Envelope definitions, continuity, compact maxima, crossing | `AllCal.qfun`, `AllCal.lm`, `AllCal.rm`, `AllCal.cont_lm`, `AllCal.cont_rm`, `AllCal.left_max`, `AllCal.right_max`, `AllCal.crossing` | AllCross.lean |
| Every finite m, attainment and common two-point lower bound against every full-word admissible competitor | `AllCal.active_compare`, `AllCal.balanced_minimax`, `AllCal.actual_all_m` | AllCross.lean, AllMinimax.lean |
| Unique balancing threshold parameter | `AllCal.lm_anti`, `AllCal.rm_mono`, `AllCal.count_surj`, `AllCal.av_strict`, `AllCal.strict_t`, `AllCal.balance_unique_order`, `AllCal.balance_unique` | AllGatesBase.lean, AllUnique.lean |
| Envelope interval bounds at threshold t=1 and t=2 | `AllCal.av1`, `AllCal.av2`, `AllCal.amono`, `AllCal.lbox`, `AllCal.rbox`, `AllCal.m_directions` | AllGatesBase.lean |
| Exact rational interval comparisons and boundary switch | `AllCal.left14_upper`, `AllCal.right15_upper`, `AllCal.gate14`, `AllCal.gate15`, `AllCal.gate15upper`, `AllCal.signs_all_m`, `AllCal.actual_gate` | AllGates.lean |
| Interior balance, threshold split, and exact first-cell maximum | `AllCal.ramp_split`, `AllCal.interior`, `AllCal.av_first_cell`, `AllCal.r_first`, `AllCal.quotient`, `AllCal.Bpos`, `AllCal.first_formula` | AllFirst.lean |

The paper's B_m corresponds to `CalLaw.K m`; L_m corresponds to `CalLaw.twoBound m`. Theorems `CalLaw.minimax` and `CalLaw.exact_error` explicitly express both sides of the minimax optimum: existence of a rule giving a uniform upper bound plus universal quantification over all admissible rules giving a witness parameter for the lower bound.

For the strict case, `CalLaw.all_lower` proves an inequality against the maximum of the regrets at λ=1/500 and λ=1/3 for every m and every allowed rule. `CalLaw.strict_after_seven` proves K_m < L_m for every natural m with m≥8. Their conjunction therefore gives strict separation at the infimum, not merely pointwise nonattainment of K_m. No compactness assumption is needed for this strict conclusion.

Proof routes: the manuscript upper bound uses monotonicity and concavity of two explicit polynomials; the Lean upper bound uses the directly verified rational Bernstein expansions in `CalBern0.lean`–`CalBern7.lean`. The manuscript lower bound compares two control-word laws by their pointwise likelihood ratio; `CalLaw.pair` establishes the same linear inequality by induction on the true ordered control word, and `CalLaw.all_lower` converts it to the max-regret bound. These routes prove the same numerical statements, not separate stronger theorems. The new all-m analytic proof and its formalization both use the exact wordwise likelihood tilt: the formal proof states the expectation inequality and the two active points without any restriction to threshold-form competitors. The binomial mass formula in the manuscript is the grouping of equally weighted words by count. Lean works directly with the recursive word expectations, so the result is not merely about a reduction assumed as a separate abstract model.

## Meaning and coverage of the new theorem

For each natural `m`, `AllCal.actual_all_m` quantifies an actual admissible test `test (qfun m t)` with parameter t in [0,m+1], a positive common envelope value `lm m t = rm m t`, and active nuisance values x<y in [0,1/6] with g(x)<0<g(y). It proves exact equality of the scaled actual joint regret `248832*jreg m (2*x)` and its y analogue to this value; it proves the uniform upper bound at every p; it proves the lower bound against the maximum of the regrets at those two same points for every admissible actual full-history rule `f : F m`. These inequalities are an exact minimax characterization and do not rely on a numerical search.

`AllCal.balance_unique` separately proves uniqueness of this balancing parameter, not uniqueness of the raw full-record optimizer. It does not assert strict evolution of t or R across m, a numerical procedure's error bound, an asymptotic rate, or any M-theory result.

## Count-boundary gate

`AllCal.actual_gate` gives t<1 when m≤14, t>1 when m≥15, t<2 when m=15, for any balanced threshold. Existence, admissibility and positive value come from `actual_all_m`, and uniqueness of the parameter from `balance_unique`. The formal interval certificates cover every p in [0,1/6]; they do not merely check a finite set of grid points. They prove strict comparison at m=14 using 527/200 and witness p=2/15, at m=15 using 13/5 and witness p=3/100, and at m=15,t=2 using 7 and witness p=1/6, all in scaled regret units. `AllCal.first_formula` proves for every m≤14 that the ratio a(p)/(C_m+a(p)(1−p)^m), where C_m=rm m 1>0, is ≤t for every p in I and attains t at some x in I; it also proves lm m t=t C_m. The paper denotes this envelope by C_m so that it cannot be confused with the previous lower bound B_m. `AllCal.interior` excludes t=0 and t=m+1. No assertions about individual maximizing nuisance locations or unverified numerical optimum estimates are included.

## Clean replay and audit

The fixed toolchain remains Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Use the version 1.1 replay runner, order, manifest and final axiom audit included with the actual verified source archive. The original v1.0 had 22 units and 214 audited named declarations. Preserve that complete replay and all its source units. The v1.1 extension has 20/20 completed units (19 mathematical units: 11 reused and eight new; plus its audit), 87 new declarations including 67 theorems, and 264 audited named declarations. The extension audit and original audit overlap; counts must not be added. Their respective manifests give exact source/dependency pins and allowed axioms. Replay must check each unit's exit code and the corresponding declarations' kernel axioms against the allowed set `propext`, `Classical.choice`, `Quot.sound`. No environment from another Mathlib revision is a substitute. The original version remains available at [DOI 10.5281/zenodo.25827825](https://doi.org/10.5281/zenodo.25827825).


Run the preserved v1.0 replay with `bash verification/replay.sh /path/to/pinned/mathlib4`. Run the extension separately with `bash verification/extension/replay.sh /path/to/pinned/mathlib4`. Both use fresh temporary source/build directories; the historical v1.0 manifest and proof map document the v1.0 Git snapshot rather than the current v1.1 files. For the v1.1 fixed archive, verify `sha256sum -c verification/SHA256SUMS` from this result directory. The extension's `logs/`, `AllAudit.log`, `all-axioms.json` and build record preserve its original clean run. No compiled artifacts are included.
