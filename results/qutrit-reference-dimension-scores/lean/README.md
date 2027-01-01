# Exact fixed-channel qutrit discrimination with a bounded finite reference

## Statement and conventions

`NTag.Qutrit.raw_all_measurements` proves that the maximum of the **single-outcome Born-probability contrast** (identity minus the explicit averaged device) is 7/9, 17/18 and 1 for reference dimensions 1, 2 and 3, respectively. All three are attained. These are contrasts, **not** equal-prior success probabilities. The operational class is defined from first principles: all finite normalized pure-state ensembles on system × reference, and one common finite detector whose rows define an adjoint contraction (`IsFilter`). There is no averaging of optimizers with different detectors. A normalized pure input and rank-one detector attain each value. Dimension-2 uses the real two-plane orthogonal to (1,1,1).

The input is an identity target at R=0. The other device uses a normalized row-phased DFT3 unitary with a spectator two-level bath in the maximally mixed state. Its input/output phases cycle through 21 actual settings with marks (0,1,4); the finite mean of the **raw density matrices before detection** is proved exactly equal to the sum of the seven Kraus outer products. The constant weights 1/3 are applied to density/probability, i.e., each Kraus amplitude has prefactor 1/√3. The contrast uses the measured matrix, not six independent averaged error values. There are no side observations of the phase or bath.

Key declarations:
- `NTag.Qutrit.left_fourier_unitary`, `right_fourier_unitary`; `root21_pow`, `root21_star`, `root21_no`.
- `physical_output_is_seven`: exact equality of full output matrices with arbitrary finite reference and any pure coefficient array.
- `two_trace` (see index for rank argument), `actual_defect`, `achieved`: actual vectors, matrix entries and explicit witnesses. `filter_compress` and `filter_bound` treat general test-row families.
- `measure_physical` / `raw_score`: actual matrix readout equals branch probabilities. `raw_all_measurements`: greatest-element operational certificate.

**Scope:** This source does not formalize identification with each convention of diamond norm via the Helstrom variational theorem, spectral decomposition of an arbitrary PSD effect or density matrix, the classification of all maximizing inputs, dimension saturation beyond the three stated values, nonzero-angle/drift expansions, continuum limits or optimization over competing devices. Such interpretations need their own justification. The exact filter-instrument statement above is unconditional. This is a mathematical model, not evidence of a laboratory implementation.

## Reproduce the kernel check

Use the fixed official Lean 4.36.0 release and mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; exact dependency versions are in `pinned-mathlib-dependencies.json` (an unmodified copy of mathlib's lockfile). No Lean objects are shipped or reused for this project.

1. Prepare a directory containing the release tree named `lean-4.36.0-linux` (download from the official leanprover/lean4 v4.36.0 release), and the official mathlib4 repository named `mathlib4` at the commit above.
2. Use that Lean toolchain for mathlib's pinned Lake dependencies and official caches (from mathlib's checkout, `lake exe cache get`, or compile the required imports).
3. From this package run `FIXED_ENV=/absolute/path/to/that/directory bash replay.sh > fresh.log 2>&1`. The script checks the pin and uses a **new empty temporary project-object directory**. It should print 15 PASS lines (14 mathematical units plus AuditQutrit) and EXIT 0.
4. `python3 check-audit.py fresh.log` rechecks the declaration ledger, permitted foundations and completed replay. `sha256sum -c SHA256SUMS` checks the supplied source/data files. The append-only build transcript is supplied separately as `verified-fresh.log`; some Lean linter messages originate from redundant tactics or simp arguments. They are not proof holes.

Only primary Lean sources, an axioms audit, dependency lock and the scoped replay transcript for this exact result are present. Reusable algebra for the phase averaging is restricted to the required declarations in Flag.lean.
