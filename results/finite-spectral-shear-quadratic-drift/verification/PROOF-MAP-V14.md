# Proof map — v1.4 sparse registration

| Claim | Main formalization | Independent extension |
|---|---|---|
| Theorem 1, true finite observation risk equivalence for at most three predetermined frame locks (arbitrary fixed sign schedule, 0 <= eta < v) | SparseInterp.interp3; Sparse.shifted_truth, Sparse.sparse_section, Sparse.three_exact | ColdStrong.strong_section, ColdStrong.three_strong; ColdReview.three_single |
| Theorem 2, selected four masks are sufficient and minimum for positive small noise | Sparse.lock_phase, Sparse.fine_lift, Sparse.four_exact, Sparse.three_risk, Sparse.minimum_frames | ColdStrong.registered_strong, ColdStrong.four_strong; ColdReview.four_single, ColdReview.zero_least |
| Theorem 3, all masks in the shared smaller noise window | Sparse.physical_primal, Sparse.primal_lower, Sparse.missing_four_lower, Sparse.joint_read, Sparse.joint_quotient, Sparse.missing_four_exact, Sparse.full_mask_table; integer data in SparseCert, SparseDualCert | ColdStrong.strong_missing_lower, ColdStrong.all_strong; ColdReview.full_single, ColdReview.strong_full_single |

Every stated comparison is a radius-set equivalence or sharp minimax bound in the actual fixed static PSD forty-state model, with the specified brightness, known gain and all post-DFT full complex readings under closed error disks. The selected prior is intrinsic phase, not an already registered absolute receiver polynomial. The stronger unit-amplitude prior is demonstrated by actual independent constructions, not obtained by assuming equality from a weakening of hypotheses. No continuum/geometry or trace-distance theorem is included. For declaration counts, pinned dependencies, exact SHA and scope, see v1.4-independent/FINAL-GATE.json and SCOPE.md. Existing v1.3 baseline is unchanged.
