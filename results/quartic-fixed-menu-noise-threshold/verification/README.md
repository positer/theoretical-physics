# Current version 1.3

[Current proof map and 50-unit source replay](v1.3-proof-map.md). The following is the historical version 1.2 proof map.

# Proof coverage and independent replay — version 1.2

This is an update of the same project technical note, version 1.0 [DOI 10.5281/zenodo.25824767](https://doi.org/10.5281/zenodo.25824767), [fixed Git source](https://github.com/positer/theoretical-physics/tree/9326f3168ec15346ba182fb98f5bb78b75c7497f/results/quartic-fixed-menu-noise-threshold), not a new result partition. The literal two-atom moment model, true degree-at-most-four polynomials bounded on all of [-1,1], fixed labeled menus, coordinatewise deterministic closed error intervals and unrestricted real decoders are unchanged.

## Inherited coverage (version 1.0)

| Manuscript assertion | Lean interface |
| --- | --- |
| True priors, known moments, target/response formulas, all physical states realized by the parameter interval | `SACQ.Prior`, `SACQHardware.ok`, `quarticResponse`, `realize`, `quarticRisk` (Radius, RealAdapter, Quartic) |
| All actual menu minimax radii and exact criterion using common data for two real priors | `SACQTwoRead.FiniteNoise.feasibleFor`, `menuPairs`, `close_iff`, `minimax_iff` (FiniteNoiseChord) |
| The predecessor optimal one-read separation curve, exact pointwise bounded family, switch root and zero/saturated endpoints | `SACQOuter.polynomialChoice`, `fullPhysical`, `inverseNoise`, `bracketedSwitch` (Full, Inverse, Root and supporting modules); `SACQHardware.zeroNoise`, `sharpSaturated` |
| Every upper-region fixed menu is bounded by the actual common pair; one specified legal probe attains all-probe minimax including threshold and saturation | `SACQTwoRead.FiniteNoise.Switch.upperBranch` (TrueUpperBranch), `wholeUpperInterior`, `thresholdToInfinity` (SwitchNoise) |
| Low-region strict improvement by two actual preselected legal probes, real decoder existence and strict total minimax improvement | `SACQTwoRead.FiniteNoise.Lower.strictInteriorChord`, `gains`, `fourStrict`, `twoGate`, `physicalStrict` (Neighborhood, ThreePositions, PhysicalPair), `belowCut`, `sharpLow` (ThresholdExact) |
| Exact threshold classification for every ε≥0, including equality of one/two/all risks at zero and above threshold | `SACQTwoRead.FiniteNoise.Lower.exactPhaseDiagram` (ThresholdExact) |

The 34-module v1.0 proof closure is retained byte-identically. The derivative presentation of the sliding integral in the prose matches a Lean proof using actual rational secants and ordered tangent slopes.

## Added coverage (version 1.1)

The namespace abbreviated below by `TwoNear` is `SACQTwoRead.FiniteNoise.TwoNear`.

| Manuscript assertion | Lean file / theorem(s) |
| --- | --- |
| Exact physical parameters, width, noise, explicit split; rational closed-interval positivity (the five table entries) | TwoNearInterval: `TwoNear.width`, `s`, `eps`, `splitAt`, `polynomialP`, `polynomialQ`, `leftSlope`, `middleP`, `middleQ`, `splitRoom`, `monoZ` |
| Weak endpoint gate in both regions and actual strict separation for every wider chord; existence of decoder | TwoNearGate: `TwoNear.twoGateClosed` |
| Valid positive calibration, cubic and quartic gap identities, actual physical pair attaining the radius | TwoNearDesign: `TwoNear.basicBounds`, `calibration`, `gapPidentity`, `gapQidentity`, `budget`, `leftMiddle`, `middleQuartic`, `actuallyFeasible` |
| Cubic is the true Chebyshev polynomial, all menus have a common-record lower bound; exact radius for specified menu, all probes and infimum over fixed two reads | TwoNearExact: `TwoNear.firstRead`, `allMenusLower`, `exactPhysical` |
| Continuous strictly decreasing noise index, unique parameter in the entire closed window and exact rational simplified noise formula | TwoNearExact: `TwoNear.epsFormula`, `hdenBounds`, `epsDecreases`, `epsContinuous`, `noiseIndexed` |
| New window overlaps old cutoff strictly, exact two-read value strictly better than one for the specified closed/open interval, equality to all for every noise at least the exact lower endpoint; both numeric endpoint brackets | TwoNearPhase: `TwoNear.overlap`, `exactNewWindow`, `endpointBrackets` |

The prose in Section 6 now uses the actual explicit start-coordinate split `(377+113*v)/1000` and the rational Bernstein positivity certificate implemented by Lean. It does not require the earlier author's separate proof by the exact crossing of the two probe slopes. The split is a sufficient, independently certified location, not an identity for the exact crossover. The original cutoff εc is still defined algebraically by the unique switch root and M; its extra decimal digits come from the retained separate rational arithmetic. New window endpoints are directly kernel checked by `endpointBrackets`, but the exact theorem uses `eps (6/25)`, not a rounded decimal.

## Added coverage (version 1.2): exact three at one noise level

The new manuscript theorem **A minimum attaining menu of size three** is the single point (v=253/1000), with exactly the rational noise and radius in the statement. `Point` abbreviates `FiniteMenuPhase.ThreePoint`; `Bridge` abbreviates `FiniteMenuPhase.ThreePointBridge`. All source names below refer to this partition's `lean/` directory.

| Proof step | Declaration(s) |
|---|---|
| True bounded-probe and two-atom common-record model; all decoders | Previously used `SACQTwoRead.FiniteNoise.minimax_iff`, `menuPairs`; `Bridge.true_witness` converts an actual permissible common chord into a lower bound. |
| Chord no menu can separate and exact rational calibration | `ThreePointBridge.lean`: `Bridge.edge_lower`; `ThreePoint.lean`: `Point.constants`. |
| Prescribed bounded reads, signed responses, exact continuum certificate in the chord center | `ThreePoint.lean`: `Point.probe0`, `probe1`, `probe2`, `menu`, `slopeLine`, `radius_gate`, `radius_geom`, `region0`, `region1`, `region2`. |
| Equality of this specific three-read menu and of the all-probe menu to the stated radius | `ThreePoint.lean`: `Point.exact_three_menu`, `Point.exact_all`. |
| One finite-menu channel must touch the support; only the affine response, not the entire polynomial, is forced | `ThreePointNecessity.lean`: `Point.must_touch`, `Point.abs_active`; `ThreePointBridge.lean`: `Bridge.contactSlope`. |
| The second arbitrary physical read cannot meet both witness constraints | `ThreePointNecessity.lean`: `Point.two_impossible`. Lean eliminates the four absolute-value sign cases using exact linear arithmetic and the same three support constraints as the paper. The two displayed positive margins group those four cases by whether the signs agree; they can also be checked by running `python3 verification/three-point-rationals.py` (standard library only). |
| Every fixed tuple of fewer than three actual reads has strictly larger risk; joint headline equality/quantifier | `ThreePointExact.lean`: `Point.fewer_than_three` and **`FiniteMenuPhase.ThreePoint.exact_minimum_three`**. `ThreePointAudit.lean` lists the axiom checks. |

Version 1.2 adds four mathematical modules and one audit to the 40 prior replay targets (45 total). The originating source-only build completed all 45 targets with exit zero, audited 48 new declarations (including 20 theorems), and retained the 40 prior source modules byte for byte; the audit admits only `propext`, `Classical.choice` and `Quot.sound`. No positive gap for the **infimum** over all two-tuples is asserted. No exact three-read interval in the noise variable, global transition, stochastic sampling, or adaptive design theorem is claimed. Polynomial coverage in the *chord center at the fixed noise* is not an interval theorem in the noise.

## Source integrity and verification boundary

In version 1.1, the proof closure of the two central mathematical statements is 39 modules (34 retained + 5 new); `TwoNearAudit.lean` is an additional signature/axiom audit, so the complete replay target contains 40 source modules. The originating cloud run compiled 43 units successfully (37 existing, 5 new mathematical modules, 1 new audit; three existing off-closure working modules are not required by the supplied results). Thirty-six new named mathematical declarations were audited. All 40 units were independently rebuilt from a fresh source-only directory in the pinned cloud environment, with exit zero for every module and byte-identical logs; see `v1.1-review-receipt.tsv`. The 34-module v1.0 closure is unchanged; its historical receipts remain available. All retained source bytes and audited new signatures are covered by the verification manifests and independent publication review. Lean 4.36.0 release commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9; Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; pinned external dependency manifest. The central old and new theorems use only propext, Classical.choice and Quot.sound. Neither machine verification nor independent AI checking constitutes human peer review or priority evidence.

The proof says nothing about arbitrary noise models, adaptive protocols, a sharp global left edge of two-read sufficiency, or a physical continuum/lattice-band measurement. For 0<ε<eps(6/25), the former strict advantage over one read remains established but exact R2 is not determined by the v1.1 window. Version 1.2 instead identifies the minimum attaining cardinality at one isolated, smaller noise level. No QWZ paper, code, or unrelated project claims are included.

## Rebuild

Use a Linux/macOS-compatible shell, Git, Python 3, Lean 4.36.0, a clean checkout of Mathlib at the pinned commit, and the eight locked dependencies. Prepare Mathlib caches in the normal way, then run `bash verification/replay.sh /absolute/path/to/mathlib4` from this partition. The script builds from a fresh source-only directory and checks the audited axioms. The mathematical source dependency closure includes the preceding single-read note (DOI 10.5281/zenodo.25751163; [fixed public source](https://github.com/positer/theoretical-physics/tree/dbaeba35a31c2f69c1eecb28d8c1636d2a844389/results/quartic-two-atom-optimal-recovery)). No dependencies or compiled object caches are redistributed.

Rights and attribution: see unchanged per-file rights in NOTICE.md. Shi Pu (project maintainer/editor) provided technical integration direction. AI participated in refining the propositions, integrating proof details, preparing text and Lean formalization, and separate review. Classical Markov/Gusev/Shadrin support results and general common-data methods are attributed as prior work.

# Version 1.4: explicit two-read excess bracket

Theorem 6 uses the same actual experiment and rational noise as Theorem 3. Let r0=1230805723/84809006028 be the all-probe minimax error at epsilon0=87914694500000000/133165157503793247. With R2 the infimum over all fixed pairs of genuine bounded quartic probes, the full kernel result is 371954/10^14 < R2-r0 <= 371956/10^14. Width 2/10^14; no exact optimizing coefficients, other noise interval, stochastic or adaptive claim.

| Manuscript | Lean interface |
|---|---|
| Exact all-probe risk and prior 3-read equality | `FiniteMenuPhase.ThreePoint.exact_minimum_three` |
| Minimum fixed pair attained | `FixedMenuGap.optimum_attained` |
| Lower bracket, any genuine fixed pair, actual arbitrary decoder | `ExplicitTwoGap.physical_two_gap`, `attained_gap` in GapCertificates |
| Upper bracket, concrete two actual bounded quartic probes | `ExplicitTwoGap.upper_physical_fin` in GapBracket, with previous `twoGateClosed`, actual four rational endpoint inequalities |
| Both bounds, attained actual optimum | `ExplicitTwoGap.optimal_bracket` in GapBracket |

The paper's alternative Bernstein upper proof is checked by the supplied `v1.4-certificate/certificate.py` with exact rational arithmetic. Its lower margins are exact, not inferred from rounded decimals. Both proofs address the true real interval-bounded probes and the true closed deterministic error model; no discretized menus are substituted.

The source-only closure adds GapCertificates, GapBracket, and GapBracketAudit to the byte-identical 50 inherited units under Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The actual 53-target replay returned EXIT0. 25 new named declarations (8 theorems) were printed; only propext, Classical.choice and Quot.sound. See `v1.4-order.txt`, `v1.4-declarations.tsv`, `v1.4-axioms.log`, `v1.4-clean-receipt.log`, and `v1.4-formal-checkpoint.zip` for all compiled source, manifest, logs and self-contained replay. No compiler, caches or compiled project objects included.

Classical polynomial support bounds, optimal recovery, continuity and compactness are retained with attribution. The revision tightens the exact same model at the old rational point, not a new general model or new independent article. No human peer review or originality claim.

Independent publication-level AI review: [review](v1.4-independent-review.md) and [self-contained replay evidence](v1.4-independent-publication-gate.zip). All 53 units independently replayed, every module log matched the originating package, and an additional theorem checked the original priors, observations and decoder quantifiers. Not human peer review.
