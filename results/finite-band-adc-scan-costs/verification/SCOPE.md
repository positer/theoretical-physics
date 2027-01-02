# Formal scope and release gate

Lean 4.36.0; mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842; upstream manifest copied verbatim from that commit, 8 entries, SHA-256 11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5. Existing upstream licenses apply. Reproducibility uses the pinned toolchain and the exact upstream dependency lock, not an unpinned version of Mathlib.

| Manuscript claim | Actual verification |
|---|---|
| Known shape, labelled accessible settings, normalized range, arbitrary real shift | AnglePolicy, anglesToLevels, policy_lift, fixed_lift_iff, adaptive_lift_iff, normalize_run |
| Actual integer floor, causal batch policy, arbitrary decoder lower and attained bound | Policy, raw, run, PairBound, CleanBound, decoder_iff |
| Fixed minimax, both error models | fixed_bound_lower, fixed_bound_attain, fixed_optimal, angle_fixed_optimal |
| Adaptive minimax, arbitrary finite horizon, both error models | feedback_local_lower, feedback_flat, feedback_local_upper, feedback_bound_attain, adaptive_optimal, angle_adaptive_optimal |
| Exact additive precision floor | sandwich, bias_eq, noise_pair_iff, noise_recover_iff, bias_recover_iff, bias_noise_floor |
| Auxiliary explicit circular gap and endpoint descriptions | Paper arguments; formal lower and upper use actual cut-free intervals and true run relations instead |
| Actual material, experiment, topology, unknown shape or relative gap | Excluded |

The exact verified formal source package has 26,358 bytes, SHA-256 bdf5918f0023902598864a113b2946ba761e62c6c45a5783b747436bdb9128eb. Its 20 internal source/evidence hashes were checked. The independent clean replay log is byte-identical to the author replay: SHA-256 282daf47a712ec6e981843f5ab5898b80ad620e026d0f68c0088dd69a920cd76. Independent review passed the original 13,941-byte TeX. Only typography was revised (emergency line stretch, bibliography alignment, and line breaking the unchanged Mathlib commit ID); a subsequent independent check carried PASS forward to exact 14,011-byte TeX SHA-256 5d05090609f87c9ecc99c570a079d6c61e88ebf04d82eff2b82917ed9271afc6. Two final TeX passes had no formatting warnings; all four rendered pages visually checked. Final PDF SHA-256 4e4114c3f702cfe281e3e8b817b8fd5a0741b1332294122ed4a53061a7bf969e.

No extra axioms, sorry/admit placeholders, laboratory claims or human peer review. Manuscript, lean project sources, and logs only; no private unpublished material or binary compilation cache.
