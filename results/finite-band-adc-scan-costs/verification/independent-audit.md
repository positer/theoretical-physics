# Independent AI review and clean Lean rebuild: PASS

January 2, 2027. This is an independent project check, not external peer review, an independent experiment, or a priority certification.

| Reviewed object | Bytes | SHA-256 |
| --- | ---: | --- |
| Final manuscript TeX | 13941 | 057eff4c0333c968e857d96833c464a9b49ba0aeda0656c62ea5a3e97578c7ea |
| Frozen formal source ZIP | 26358 | bdf5918f0023902598864a113b2946ba761e62c6c45a5783b747436bdb9128eb |
| Accompanying upstream Mathlib dependency manifest | 2811 | 11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5 |
| Independently generated rebuild transcript | 8276 | 282daf47a712ec6e981843f5ab5898b80ad620e026d0f68c0088dd69a920cd76 |

**Replay.** Extracted the frozen ZIP, verified its 20 SHA256SUMS entries, and rebuilt in a fresh directory with no project oleans. Ran on the cloud using the fixed external Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib (fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Thirteen of thirteen modules passed (12 mathematical, one audit), exit 0; the independently generated log is byte-identical to the authors' source archive log. Only tactic-style warnings. The declaration-name inventory matches all 91 axiom audit entries (60 theorems, 27 definitions, two abbreviations, two inductive definitions); reported axioms are contained in propext, Classical.choice and Quot.sound. No proof placeholders or additional axioms found. The eight-entry transitive dependency lock is from the identified upstream commit.

**Mathematical scope.** Both fixed and whole-batch adaptive minimax values for the finite, deterministic, unsaturated scalar model are supported, including impossibility below the stated error and existence at equality. The model has a known shape with full closed image, arbitrary real common offset per batch, unbounded real shift, repeated settings allowed, no within-batch feedback, arbitrary deterministic real decoder, and either readwise bounded pre-quantization errors or one unknown global bias. The actual integer observation, policy tree, decoding and energy-to-setting lift are present in the formalization. The independent proof review included W=0, n=1, K=1, unequal angle lists between batches, duplicated angles, transition equalities, right-open cells, and post hoc consistency of noise-only histories. Such histories can occur in the box model but not the bias model; the models need not agree transcript by transcript.

**Coverage limits.** The per-design cyclic-gap identity and explicit per-transcript interval endpoints are correct paper arguments, not separate Lean theorem statements. The two global optima and noise equivalences do have complete formal statements. The physical application is conditional on a known continuous band; no claim about an arbitrary impurity branch, unknown relative gap, topological-index measurement or actual device is certified. The references support the limited comparison with published quantization and vacancy-supercell models. The author/AI contribution statement is present. No broader novelty or correctness certification is implied.

This check binds the source artifacts above. PDF rendering and distribution are separate checks.
