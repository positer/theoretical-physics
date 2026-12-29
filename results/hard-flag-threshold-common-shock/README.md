# A hard per-snapshot readout threshold for identifying finite common-shock hypergraphs

Version 1.0 — project technical note. Maintainer/editor: Pu Shi (蒲实).

For a calibrated independent minimum-shock model, with n vertex-labeled sites and integer degree bound D≥1 (parallel edges and isolated sites permitted), all nonempty support multiplicities are uniformly recoverable if and only if the hard per-snapshot total read budget B is at least min(n, floor(log₂D)+2). Below it, two actual admissible models have identical finite adaptive randomized transcript laws, with worst error ≥1/2. Above the threshold, a true one-flag-per-selected-site rotation and independent block estimator attain graph-independent confidence with O(log(1/ε)) snapshots for fixed parameters.

The classical minimum-volume trade bound is prior art; see Ghorbani et al., arXiv:1810.02296v2, Lemma 4. The note studies the link to this calibrated, binary shared-minimum experiment, not a general trade theorem or priority claim. It asserts no optimal sample dependence on varying n,D,γ, no efficient inversion, no unknown-calibration theorem, and no physical M-theory or quantum measurement result. Its expected-budget example is explicitly a separate paper argument.

- [Manuscript PDF](manuscript/note.pdf) / [TeX](manuscript/note.tex).
- [Verification record](verification/README.md) and [artifact hashes](verification/SHA256SUMS).
- Actual top-level Lean declarations: ARM05.Cap.statistical_power, ARM05.Cap.all_budget_floor, ARM05.Cap.risk_design, ARM05.Cap.actual_logrisk, ARM05.Cap.no_parametrization. Manuscript dotted references are source-file/theorem locators.
- [Rights and attribution](NOTICE.md). No new license is granted by implication.

Independent AI paper and publication-level semantic review, true cloud Lean 4.36.0/Mathlib fixed build. Not human peer review, institutional endorsement, or an arXiv submission. AI participated in and refined proposition construction, completed and integrated mathematical proofs, developed Lean 4 formalizations, and performed independent checks. Pu Shi provided technical integration direction as project maintainer/editor.

Zenodo versioned archive: [DOI 10.5281/zenodo.25755594](https://doi.org/10.5281/zenodo.25755594) (published version 1.0).
