# Five-frame recovery of a marked finite spectral shear under quadratic receiver drift

**Version 1.1 — project technical note.** Maintainer/editor: Pu, Shi.

**Zenodo archive (version 1.1):** [DOI 10.5281/zenodo.25835834](https://doi.org/10.5281/zenodo.25835834); [all versions](https://doi.org/10.5281/zenodo.25829998); [fixed v1.1 publication commit](https://github.com/positer/theoretical-physics/tree/0e3dd090b27f15d1956735915ac164c1353c29d1/results/finite-spectral-shear-quadratic-drift).

**Previous Zenodo archive (version 1.0):** [DOI 10.5281/zenodo.25829999](https://doi.org/10.5281/zenodo.25829999). Archived source: [fixed publication commit](https://github.com/positer/theoretical-physics/tree/7e0f8f6cbcbf1f8d37dd77d9ac28271f8af0f554/results/finite-spectral-shear-quadratic-drift).

For a specified finite separated spectral model with one common normalized positive-semidefinite state and fixed finite angular measurement matrix, five frames beginning at zero and signed boosts (+,+,−,−,−) remove quadratic relative receiver phase drift. Two multiplicative differences give a coarse and a fine phase; reused observations imply a sufficient joint phase-bound of 36 arcsin(η/v). With the stated visibility, branch, gain and positive metric conditions, reconstruction from actual noisy complex coefficients yields a nonsingular estimated matrix and Euclidean error bound for the shear h. The finite result also covers the affine three-frame endpoint, exact scalar alias conditions and a full raw-record ambiguity on a specified support at h=0. Four-frame obstruction concerns the fixed zero-start grid only; no arbitrary shifted, adaptive or continuous clock claim.

Version 1.1 retains all previous results and adds a sharp deterministic reduced five-phase risk comparison for two fixed zero-start, primitive-period sign schedules with arbitrary quadratic drift. For closed coordinate phase-noise radius ρ, the new code B=(+,+,+,−,−) attains 3ρ/4 for 0≤ρ<π/30; code A=(+,+,−,−,−) attains 9ρ/8 for 0≤ρ<π/18. At ρ≥π/30 code B has a lower bound π/5, so A is preferred over that interval up to but not including π/18. Exact lower bounds refer solely to normalized phase ratios, not all raw detector data; the physical finite-device upper bounds extend to both codes under the stated visibility, branch and invertibility hypotheses. No exact post-jump risk is asserted.

The v1.1 source was independently clean-replayed: 35/35 compilation units, 7 added mathematical modules, 61 new audited declarations including 31 theorems, standard Lean axioms only. Prior 27 .lean files remain identical. See the proof map and v1.1 source archive.

See [manuscript](manuscript/note.pdf), [proof map](verification/PROOF-MAP.md) and [reproduction and audit](verification/README.md). The exact 27 compilation units and the 54 newly named theorems were independently replayed; the new-theorem audit uses only the three standard Lean axioms. This is a conditional finite-model technical note, not a continuum operator-domain result, experimental realization, general phase-unwrapping invention, or claim of priority or human peer review.

The earlier [marked-torus technical note](../marked-torus-curvature-recovery/README.md) ([DOI 10.5281/zenodo.25756592](https://doi.org/10.5281/zenodo.25756592)) addressed a different four-modulus G² recovery question, not this signed complex drift protocol.

[Rights and attribution](NOTICE.md).
