# Three exact reference-dimension scores for a finite qutrit channel

Project technical note, v1.0 (1 January 2027). Public archival DOI: [10.5281/zenodo.25865823](https://doi.org/10.5281/zenodo.25865823). The archived source is the fixed commit 4c15579f0ffcd71ef41dffc48e4abd8300cfe7f9.

For the fixed seven-Kraus channel versus identity, the greatest signed one-outcome Born-probability contrasts for reference dimensions 1, 2, 3 are respectively 7/9, 17/18, 1. The result covers finite ensembles of normalized coefficient matrices and a common arbitrary finite contraction detector. The same scores hold for the constructed 21-setting averaged qutrit Fourier device with a maximally mixed spectator qubit bath and with the setting label discarded.

- [Manuscript](manuscript/qutrit-filter.pdf) and [TeX](manuscript/qutrit-filter.tex).
- [Formal scope map](verification/SCOPE.md).
- [Verified Lean source and reproducibility instructions](lean/README.md).
- [Independent clean source gate](verification/independent-source-gate.txt).

All 15 compilation units (14 mathematics plus audit) passed a separate fresh Lean 4.36.0 replay; 148 declared names including 89 public theorems use only the three standard foundations. See the exact lock and both log files. Some linter warnings are nonblocking.

The main exact statements are `NTag.Qutrit.arbitrary_filter_maxima` and `NTag.Qutrit.raw_all_measurements`. The usual effect/spectral/Helstrom interpretation is mathematical context, not a separately formalized general trace-norm API. No claims about other reference sizes, maximizing-input classification, nonzero evolution angles, unaveraged protocols or laboratory performance are included. Full-reference perfect discrimination is established by Sacchi; known general and exact different-model hierarchies are cited. This is a narrowly scoped explicit benchmark, not a historical priority or journal-level novelty claim.

Pu, Shi is the project maintainer/editor. Independent checking means a separate AI-agent review and fresh Lean replay, not human peer review. No additional reuse license is granted. See [provenance](notices/NOTICE.md).