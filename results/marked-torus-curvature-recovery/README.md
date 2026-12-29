# Four Fourier-mode density jets on a marked flat torus: exact reconstruction, deletion witnesses, and stability

Version 1.0 — project technical note. Maintainer/editor: Pu Shi (蒲实).

For a fixed finite square Fourier packet with normalized Haar measure and calibrated marking, bandwidth, weights, and time, four second-time derivatives of the modulus (not squared modulus) of density Fourier coefficients identify a real symmetric PSD dispersion G, independently of the unknown translation. All four individual menu deletions admit distinct positive definite witnesses at every N≥1. The linear decoder of G² has sharp unrestricted calibrated-data max-norm to Euclidean-operator norm 3/(2D), D=4N²−1. The square-root recovery is 1/2-Hölder globally and Lipschitz above a positive spectral floor; the boundary exponent is sharp. A buffered estimator handles arbitrary bounded calibrated derivative errors, including indefinite raw decoded squares.

The underlying density autocorrelation and quadratic-form optical geometry are prior art; see Aïssiou–Jakobson–Macià (2012) and Budzinskiy (2020). This finite four-mode theorem does not assert historical priority, general inverse geometry, minimum arbitrary measurement count, an optimal nonlinear minimax constant, or finite-shot derivative-estimation guarantees. Singular G is a dispersion, not a nondegenerate inverse metric.

- [Manuscript PDF](manuscript/note.pdf) / [TeX](manuscript/note.tex).
- [Verification record](verification/README.md), [frozen Lean source, instructions, logs and pins](lean/README.md), and [artifact hashes](verification/SHA256SUMS).
- Actual main declarations: TorusExact.measured_psd_iff, any_three_fail, dec_measured, dec_op_bound, dec_op_sharp, measured_pair, measured_pair_floor, measured_noisy_sqrt_when_psd, buffered_reconstruction, no_higher_holder_at_rank_one.
- [Rights and attribution](NOTICE.md). No new license is granted by implication.

Independent AI paper and publication-level semantic review accompanied the actual cloud Lean 4.36.0 build, with 20 clean modules and 100 named theorem audits. Not human peer review, institutional endorsement, or an arXiv submission. AI participated in and refined proposition construction, completed and integrated mathematical proofs, developed Lean 4 formalizations, and independently checked them. Pu Shi provided technical integration direction as project maintainer/editor.

Zenodo versioned archive: [DOI 10.5281/zenodo.25756592](https://doi.org/10.5281/zenodo.25756592) (published version 1.0).
