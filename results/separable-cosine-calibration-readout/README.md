# Sharp relative-error thresholds for distinguishing separable cosine profiles

Project technical note v1.0 — January 2, 2027.

DOI: [10.5281/zenodo.25895748](https://doi.org/10.5281/zenodo.25895748). [Fixed verified source](https://github.com/positer/theoretical-physics/tree/44f52bbf531c0f5ecd4b72be6c7207027f4b7a24/results/separable-cosine-calibration-readout).

Two ordered amplitude fractions p and q with 1/2 < q < p < 1 determine two separable two-harmonic profiles. Each possible calibration can have its own positive gain, baseline, phase origins and axis assignment. The error at every setting is adversarial and closed, bounded by a fraction of the *true continuous half-range* of the corresponding noiseless trace.

- Full torus: the exact ambiguity threshold is (p−q)/(p+q).
- Cartesian product of an identical nonempty compact angular sensor set: multiply this by the attained minimum directional half-width γ of the corresponding unit-circle points.
- Regular grids N ≥ 2: γ = cos(π/N) for even N and (1+cos(π/N))/2 for odd N.
- Aligned cross (one row and one column through the same angular anchor): threshold γ(p−q)/2; 2N−1 distinct readings. Equality admits a common trace.

These are deterministic identifiability thresholds, not a guarantee of laboratory resolution, an optimal design among all protocols, or a claim about a microscopic QWZ Hamiltonian. Classical polygon widths and bounded-error methods are explicitly credited.

**Files**

- `manuscript`: self-contained TeX and PDF.
- `lean`: exact pinned Lean 4.36.0 / Mathlib revision fc4f59e source archive; ten substantive modules plus audit. Standard axioms only. No proof placeholders.
- `verification`: proof coverage, independent replay, dependency manifest, hashes and reproduction instructions.

Pu, Shi serves as project maintainer/editor and supplied the technical integration direction. AI assistance developed and refined the propositions, supplied and organized mathematical proofs, constructed Lean 4 formalizations and performed a separate adversarial review. This is a project technical note, not a human peer-reviewed publication. Existing rights retained; no additional license is granted by this archive.
