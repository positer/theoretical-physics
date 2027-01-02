# Theoretical Physics

A public archive of independently verified research manuscripts and their accompanying Lean 4 formalizations.

## Publication standard

Only self-contained manuscripts whose stated main results have passed end-to-end formal verification and independent review are added. Each release will include the manuscript, matching Lean 4 source, pinned toolchain and dependencies, build instructions, and a verification manifest. Claims covered only by partial or finite-model checks are not published here as fully verified results.

## Repository layout — one independent result per partition

Each self-contained research result has its own directory under `results/`, independent of the research program that produced it. Keep all materials for that result together:

```text
results/
  <result-slug>/
    README.md          # result, scope, citations and version
    manuscript/       # manuscript source and PDF
    lean/             # Lean 4 source, pinned toolchain and dependencies
    verification/     # build instructions, proof coverage and audit manifest
```

Related or superseding versions of the same result stay in its existing partition with clear version history; independent results get separate partitions.

First project technical note: [negative-overlap two-slot unambiguous discrimination](results/negative-overlap-two-slot-usd/README.md). Its full proof has passed Lean 4 kernel verification and independent AI cold replay; this is not human peer review. 

Second project technical note: [fixed-fidelity ordering reversals in three-state non-repeating USD](results/three-state-fixed-fidelity-usd/README.md). Full phase diagram and operational reversal theorem; 38 compilation units and 329 inherited/new declarations independently replayed. Licenses and source attribution are stated in each manuscript package.

Third project technical note: [four-level fixed-Choi ordering reversals](results/four-level-fixed-choi-usd/README.md). Exact fixed-dimension operational theorem and all-radius classification, 28 compilation units and 100 audited named theorems independently replayed. No minimum-dimension claim.

Fourth project technical note: [one bounded quartic observation on a two-atom moment fibre](results/quartic-two-atom-optimal-recovery/README.md). An exact attained single-observation minimax curve for all bounded noise levels, with explicit optimal probes and 19 clean Lean compilation units. Not a claim about optimal adaptive observations or human peer review.

Fifth project technical note: [a hard per-snapshot readout threshold for finite common-shock hypergraphs](results/hard-flag-threshold-common-shock/README.md). Exact calibrated binary-observation threshold, arbitrary finite adaptive randomized lower bound and confidence upper bound; 40 verified dependency modules. Not a general noisy reconstruction or M-theory measurement result.

Sixth project technical note: [four Fourier-mode density jets on a marked flat torus](results/marked-torus-curvature-recovery/README.md). Exact finite-packet reconstruction, all-menu deletion witnesses, sharp calibrated linear inverse and square-root stability; 20 clean Lean modules, 100 theorem audits. Not general inverse geometry or finite-shot estimation.

Seventh project technical note: [when one bounded quartic observation is as informative as all of them](results/quartic-fixed-menu-noise-threshold/README.md). Version 1.5 adds five exact attaining fixed-menu cardinalities (2, 4, 8, 10, 18) at specified rational points, retaining the prior threshold, two-read window, isolated three-read optimum and quantitative gap. New 33-unit independent Lean replay and two independent audit modules; no adaptive, continuous phase-diagram or asymptotic claim. DOI [10.5281/zenodo.25888680](https://doi.org/10.5281/zenodo.25888680); [fixed source](https://github.com/positer/theoretical-physics/tree/99ee3d4d332e48cc5ca3d1baf36e8f9abde88c4f/results/quartic-fixed-menu-noise-threshold).

Eighth project technical note: [when two endpoints certify minimax regret](results/negative-calibration-endpoint-threshold/README.md). Version 1.1 proves an exact minimax calibration threshold for every finite number of independent negative-control flags in the fixed model; 31 clean independently replayed units. Not a general minimax novelty or topology claim. DOI [10.5281/zenodo.25834377](https://doi.org/10.5281/zenodo.25834377).

Ninth project technical note: [five-frame recovery under quadratic receiver drift](results/finite-spectral-shear-quadratic-drift/README.md). Version 1.5 determines exact physical trace-distance preparation costs for every mask and phase, including the unique optimal midpoint brightening exception for two slipped frames; 99 cumulative independently clean-replayed Lean units, 151 new theorems. Retains the earlier calibration and measurement results. Not a marked-target minimax-risk, general Penrose, or experimental claim. DOI [10.5281/zenodo.25894799](https://doi.org/10.5281/zenodo.25894799); prior [v1.4](https://doi.org/10.5281/zenodo.25890151). [Fixed source](https://github.com/positer/theoretical-physics/tree/67dc30370be2e8b29acad65a8022e9d5982c8154/results/finite-spectral-shear-quadratic-drift).

Tenth project technical note: [three exact reference-dimension scores for a finite qutrit channel](results/qutrit-reference-dimension-scores/README.md). Version 1.2 proves the full-angle coherent-target score, exact minimum reference dimension for attaining it, sharp unassisted cap/plateau, and complete acute-sector curves for the fixed 21-setting qutrit instrument. The v1.0 identity and v1.1 arbitrary mixing at positive resonance results are retained. 47 independently replayed Lean units, 345 named declarations/238 theorems. No general mixed-target, complexity or laboratory claim. DOI [10.5281/zenodo.25897304](https://doi.org/10.5281/zenodo.25897304); prior [v1.1](https://doi.org/10.5281/zenodo.25892330), [v1.0](https://doi.org/10.5281/zenodo.25865823). [Fixed source](https://github.com/positer/theoretical-physics/tree/52757b91dfe9e44a892ef46e1b666511b51251c6/results/qutrit-reference-dimension-scores).

Eleventh project technical note: [locating a translated band with a common quantizer offset](results/finite-band-adc-scan-costs/README.md). Exact finite fixed and between-batch adaptive minimax errors and the additive deterministic error floor, in the known-shape absolute-shift model. 13 independently replayed Lean units; not a laboratory or relative-gap claim. DOI [10.5281/zenodo.25891238](https://doi.org/10.5281/zenodo.25891238); [fixed source](https://github.com/positer/theoretical-physics/tree/8125837c8208acb14bd6730b6de68091e6801257/results/finite-band-adc-scan-costs).

Twelfth project technical note: [reading a center-lift ambiguity in a local G₂ gauge sector](results/lens-center-lift-winding-readout/README.md). Version 1.1 proves exact single-use five-label perfect identification at winding 12 and ten-label maximum success 4/5 first attained at winding 14, with independent path reference and finite mixed inputs. Retains v1.0 binary 2/9 budgets. 33 independently clean-replayed Lean units, 270 named declarations/184 theorems, plus a separate exact normalized POVM bridge. Conditional local model, not global compactification or experimental observation. DOI [10.5281/zenodo.25898297](https://doi.org/10.5281/zenodo.25898297); prior [v1.0](https://doi.org/10.5281/zenodo.25893441). [Fixed source](https://github.com/positer/theoretical-physics/tree/0f2c9a7d012781aab7ea0f348743a974ef514115/results/lens-center-lift-winding-readout).

Thirteenth project technical note: [sharp relative-error thresholds for separable cosine profiles](results/separable-cosine-calibration-readout/README.md). Exact full scan, compact Cartesian scan, regular odd/even grids and aligned cross, with independent calibration and bounded relative error. 11 independently clean-replayed Lean units, 62 theorems and 91 audited declarations. Not a physical band or instrumentation claim. DOI [10.5281/zenodo.25895748](https://doi.org/10.5281/zenodo.25895748); [fixed source](https://github.com/positer/theoretical-physics/tree/44f52bbf531c0f5ecd4b72be6c7207027f4b7a24/results/separable-cosine-calibration-readout).

## 中文说明

本仓库仅发布经过完整独立审查与 Lean 4 核验的理论物理手稿及对应形式化代码。按独立成果分区存放，每项成果的论文、Lean4 项目和核验记录集中于同一分区；尚未完成核验的材料不公开。
