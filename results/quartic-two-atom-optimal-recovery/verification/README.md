# Reproducibility and statement coverage

## Model-to-kernel map

| Manuscript assertion | Formal interface (source file) |
|---|---|
| Real line and genuine bounded two-slot laws (nonnegative mass, sum one), exact known moments, target E[1/(2−X)] | `SACQ.Prior`, `integral`, `holdout`, `fiberCriterion` (Radius); `realRadiusIff` (RealAdapter); `SACQHardware.ok`, `q`, `hw`, `rfun`, `g` (Quartic) |
| A single noisy expectation, all bounded real polynomials and arbitrary estimators; actual achievable radii | `SACQHardware.achievable` (Sharp); `quarticResponse`, `realize`, `quarticCurve`, `quarticRisk` (Quartic); `SACQOuter.physicalNormalize` (Signed) |
| Signed far-pair necessity, including competitors with folds | `directedFar`, `signedEdgeForFar`, `closedNecessary` (Signed) |
| Monotone probes attain the two signed endpoint test at equality | `SACQChord.actualEndpoint`, `SACQActual.physicalMinimum`, `SACQDecoder.inverse`, `SACQGate.singleWidth`, `SACQClosed.exactFixed` (Chord, Actual, Decoder, Gate, Closed) |
| Pointwise bounded quartic achieving the supporting observable | `SACQHardware.zFactor`, `zContinuousHardware`, `zRawAlternates`, `fourPoint`, `zSupports` (ZSupport) |
| One globally attaining probe and its branch for every interior t; no universal uniqueness claim | `SACQOuter.outerCertificate` (Dual), `optimalDesign` (Design), `polynomialChoice` (Full); Root/Branch supply balance parameter and exact switch polynomial. L/D in the note = ell/rho in Lean. |
| Separation curve, continuity on the closed interval, interior strict increase, endpoints, unique inverse, attained intermediate risk | `SACQOuter.M`, `maximumGate`, `strictInterior`, `endpoints`, `continuousCurve`, `inverseNoise`, `minimaxInterior` (Inverse) |
| Noise zero, saturated risk, complete trichotomy and attainment for every ε≥0 | `SACQHardware.zeroNoise` (Zero), `sharpSaturated` (Sharp), `SACQOuter.fullPhysical` (Full) |

`IsLeast` in the main theorem is both feasibility and lower bound, not an infimum-only guarantee. The inverse parameter is unique; uniqueness of every optimal q/f is not part of the theorem. The manuscript occasionally uses a different elementary argument for a supporting step (target-coordinate connectedness; a sliding integral), leading to the same formal statement. The compiler checks Lean, not the prose, bibliographic priority, or empirically realized hardware.

## Source integrity and audit

The SHA-256 of the original formal-source/receipt archive is `cd1419891e2a658565a667cde2f28a838e55bcd0375aa75d1b920ab586eead8f` (50,612 bytes). All 19 included project Lean sources are byte-for-byte unchanged; all 19 checks in [strict-receipt.log](strict-receipt.log) exited zero. The 14 inherited files and five closure files (Signed, Dual, Design, Inverse, Full) are distinguished in [audit-final.txt](audit-final.txt). Twenty-six newly listed named theorems use no nonstandard axioms in the receipt. The model uses standard Mathlib real numbers and classical reasoning (propext, Classical.choice, Quot.sound); the full source audit found no added axioms, sorry, admit, or sorryAx. Finite numerical certificates are not prerequisites for the main theorem.

## Clean build

Prerequisites: Linux/macOS shell, Git, Python 3, elan/Lake with the pinned Lean toolchain (4.36.0). Use a fresh checkout of public Mathlib at **fc4f59e577feb1a4956671bc04ac18aaaf8cd842**. Its transitive revision lock is also supplied at `../lean/lake-manifest.json`; this is Mathlib's lock, not a standalone project lakefile. The expected Lean binary commit is `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.

```sh
git clone https://github.com/leanprover-community/mathlib4.git mathlib4
git -C mathlib4 checkout --detach fc4f59e577feb1a4956671bc04ac18aaaf8cd842
(cd mathlib4 && lake exe cache get)
bash verification/replay.sh /absolute/path/to/mathlib4
sha256sum -c verification/SHA256SUMS
```

Run the last two commands from the result-partition root. The Mathlib cache is external and may be large. `replay.sh` verifies revision, lock and compiler, copies source only to a fresh directory, and writes intermediate files and logs there. No precompiled project file is used. A replay requires a working pinned external toolchain, not the writer's filesystem or credentials. The PDF is compiled from the included TeX source with ordinary pdfLaTeX (run twice).
