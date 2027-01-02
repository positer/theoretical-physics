# Locating a translated band with a common quantizer offset

Project technical note v1.0, January 2, 2027. Independent AI mathematical review and clean Lean 4 replay passed. The result is the exact finite deterministic minimax error for a known continuous band shape, unknown real absolute energy shift, free known common offset in each batch, and an unsaturated unwrapped integer floor readout. For K batches of n settings, step Delta and width W, the optimal fixed error is d + max{Delta/(Kn), Delta/K-W}/2; the adaptive error is d + w_K/2, where w_1=max{Delta/n,Delta-W}, w_next=max{w/(n+1),(w-W)/2}. Both arbitrary componentwise bounded errors and one common bias have the same minimax value. Adaptation is between entire batches only. Repeated settings are allowed.

- [Manuscript PDF](manuscript/finite-band-adc.pdf) and [TeX](manuscript/finite-band-adc.tex).
- [Lean source, exact scope and build instructions](lean/README.md).
- [Independent clean replay](verification/independent-audit.md) and [scope map](verification/SCOPE.md).
- [Provenance and rights](notices/NOTICE.md).

All 13 modules (12 mathematical plus audit) passed independent clean compilation on Lean 4.36.0 and pinned Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. All 91 source-authored declarations (60 theorems) were audited; only standard axioms. The main optimality results use actual integer observations, causal policies, and arbitrary deterministic decoders. The explicit per-design circular-gap lemma and per-transcript interval explanation are paper arguments; the main minimax equalities are fully formalized. Not a theorem about a real instrument, a microscopic band, a relative gap, topology, or generalized quantization novelty. This is not human peer review.

Public archival DOI: [10.5281/zenodo.25891238](https://doi.org/10.5281/zenodo.25891238). Frozen archived source: [commit 8125837c8208acb14bd6730b6de68091e6801257](https://github.com/positer/theoretical-physics/tree/8125837c8208acb14bd6730b6de68091e6801257/results/finite-band-adc-scan-costs). Published PDF and source ZIP were re-downloaded and SHA-256 matched.
