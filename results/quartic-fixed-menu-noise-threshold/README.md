# A fixed-menu noise threshold for bounded quartic observations

Project technical note, version 1.0. Shi Pu (蒲实), project maintainer and editor.

**Zenodo archive (version 1.0):** [DOI 10.5281/zenodo.25824767](https://doi.org/10.5281/zenodo.25824767). The archived source is the [fixed publication commit](https://github.com/positer/theoretical-physics/tree/9326f3168ec15346ba182fb98f5bb78b75c7497f/results/quartic-fixed-menu-noise-threshold).

## Result

For real two-atom laws on [-1,1] with mean zero and second moment 1/4, we estimate E[1/(2−X)] through expectations of real polynomials of degree at most four, bounded by one on the entire interval. Every observation has an independent deterministic error in the closed interval [-ε,ε]; the menu is fixed before observations, and the decoder is arbitrary.

There is a precisely defined threshold εc≈0.667417082034169. For every positive ε below this threshold, two suitably chosen fixed probes strictly improve the best possible single-probe minimax error. For ε=0 or ε≥εc, one probe suffices to attain the minimax error of every probe together (and two probes have the same optimal error). The threshold equality is included. At ε≥3/4 the entire target span is indistinguishable and the constant midrange estimate suffices. The note does not provide the exact low-noise two-probe minimax value, assert equality with all probes there, or treat stochastic errors, adaptation, or material measurements.

The decimal threshold is explanatory: the exact definition uses the certified switch root and the single-read separation function of the [preceding technical note](../quartic-two-atom-optimal-recovery/README.md), [DOI 10.5281/zenodo.25751163](https://doi.org/10.5281/zenodo.25751163). The new contribution is the comparison across fixed single, pair and continuum menus, not the classical support extremal or predecessor single-observation curve.

- [Manuscript](manuscript/note.pdf) · [TeX](manuscript/note.tex).
- [Proof coverage and reproducibility](verification/README.md) · [Lean sources](lean/) · [Checksums](verification/SHA256SUMS).
- [Rights and attribution](NOTICE.md).

**Contributions.** 蒲实（项目维护者／编辑）提供技术整合方向。AI 参与并完善命题构造，补全数学证明与整合推导，构建 Lean 4 形式化，并参与独立复核。Independent AI review and Lean kernel verification are not human peer review or journal acceptance.
