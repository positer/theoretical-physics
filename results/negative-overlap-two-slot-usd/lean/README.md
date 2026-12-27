# Lean 4: two-slot unambiguous discrimination

The eight application modules are byte-for-byte the frozen source that was independently cold-compiled. `Audit.lean` prints the axioms of the standalone theorem and its supporting declarations. The source file hashes and scope audit appear in `../verification/`. This is the standalone two-place, negative-real-overlap theorem, not the additional complex or three-place results.

**Replay:** install official Lean 4.35.0 (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`); obtain mathlib4 revision `56a005855ea17e0b0958f73ec801ae140b0a1679` with dependencies pinned by `mathlib-lake-manifest.json`; provision mathlib's official build cache. Then set `LEAN_HOME` to the Lean toolchain directory and `MATHLIB` to the mathlib checkout. Run `bash compile.sh` from this directory. No generated `.olean` artifacts or large caches are distributed.

Main declaration: `Nielsen.Operational.allN_two` in `Operational.lean`. The exact operational meaning of `Achieves` and the Gram feasibility equivalence are proved in `Measurement.lean` and `Physical.lean`; the remaining modules prove the analytic result with no custom axioms or sorry. The audit script includes the theorem and its dependencies.

**Attribution:** comparison source `the-omega-institute/trureturing` at commit `0ebbadbe2d10135cde8e8af678c1aa70e8211b99`, Apache 2.0; include the upstream license text as provided. Public positive-s theorem and methods are credited, not treated as a proof for negative s. The attribution does not assign a new license to the manuscript. See the manuscript's bibliography for original research sources.
