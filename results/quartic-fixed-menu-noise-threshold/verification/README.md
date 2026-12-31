# Proof coverage and independent replay

The result is for the literal two-atom moment model, true degree-at-most-four polynomials bounded on all of [-1,1], fixed ordered menus, coordinatewise deterministic closed error intervals and unrestricted real decoders.

| Manuscript assertion | Lean interface |
| --- | --- |
| True priors, known moments, target/response formulas, all physical states realized by the parameter interval | `SACQ.Prior`, `SACQHardware.ok`, `quarticResponse`, `realize`, `quarticRisk` (Radius, RealAdapter, Quartic) |
| All actual menu minimax radii and exact criterion using common data for two real priors | `SACQTwoRead.FiniteNoise.feasibleFor`, `menuPairs`, `close_iff`, `minimax_iff` (FiniteNoiseChord) |
| The predecessor optimal one-read separation curve, exact pointwise bounded family, switch root and zero/saturated endpoints | `SACQOuter.polynomialChoice`, `fullPhysical`, `inverseNoise`, `bracketedSwitch` (Full, Inverse, Root and supporting modules); `SACQHardware.zeroNoise`, `sharpSaturated` |
| Every upper-region fixed menu is bounded by the actual common pair; one specified legal probe attains all-probe minimax including threshold and saturation | `SACQTwoRead.FiniteNoise.Switch.upperBranch` (TrueUpperBranch), `wholeUpperInterior`, `thresholdToInfinity` (SwitchNoise) |
| Low-region strict improvement by two actual preselected legal probes, real decoder existence and strict total minimax improvement | `SACQTwoRead.FiniteNoise.Lower.strictInteriorChord`, `gains`, `fourStrict`, `twoGate`, `physicalStrict` (Neighborhood, ThreePositions, PhysicalPair), `belowCut`, `sharpLow` (ThresholdExact) |
| Exact threshold classification for every ε≥0, including equality of one/two/all risks at zero and above threshold | `SACQTwoRead.FiniteNoise.Lower.exactPhaseDiagram` (ThresholdExact) |

The main theorem uses an exact root of the switch polynomial and the separation curve (M); the displayed approximate epsilon threshold is numerical orientation, not a standalone machine-verified decimal enclosure. The formal result does **not** assign an exact low-branch two-probe risk or assert that it equals all-probe risk. No statement about adaptive or stochastic observation, real QWZ bands, or human peer review is made.

## Source integrity

All 34 Lean modules comprise the exact import closure of the central theorem. They are byte-for-byte the sources that were compiled in the original 37-module working build, of which three modules not imported by the theorem were excluded. The independent reviewer then rebuilt all **34** from a fresh source-only directory in the pinned environment, exit code zero for every module. The object hashes and log hashes are identical to the corresponding successful original builds. The final source/log mapping is in `closure.tsv` and `clean-receipt.tsv`, and actual replay stdout is in `replay.log`. No compiled object is bundled.

All 19 modules inherited from the previous public single-read [version](https://github.com/positer/theoretical-physics/tree/dbaeba35a31c2f69c1eecb28d8c1636d2a844389/results/quartic-two-atom-optimal-recovery) are byte-identical to their fixed Git blobs. The additional modules are also fixed by their hashes. The central `exactPhaseDiagram` theorem and `belowCut`, `sharpLow`, `thresholdToInfinity` report only Lean's standard `propext`, `Classical.choice`, and `Quot.sound`; see `main-axioms.txt`. No custom axioms or proof placeholders are used. Verification checks the precise statements, not bibliographic priority or hardware realization.

## Clean rebuild

Use a Linux/macOS-compatible shell, Git, Python 3, Lean 4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), and the supplied version-locked external Mathlib 4 checkout, commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The manifest records the eight external dependencies. This is not a standalone Lake manifest.

```sh
git clone https://github.com/leanprover-community/mathlib4.git mathlib4
git -C mathlib4 checkout --detach fc4f59e577feb1a4956671bc04ac18aaaf8cd842
(cd mathlib4 && lake exe cache get)
bash verification/replay.sh /absolute/path/to/mathlib4
sha256sum -c verification/SHA256SUMS
```

Run the final two commands from the result partition. The external Mathlib cache is not shipped. The replay copies exactly the 34 source files into a freshly created directory, checks the external version/manifest and prints the resulting logs and final axiom audit. No old `.olean` files are relied upon.
