# Independent publication gate: #12 M-ARCH-06 / v1.1

**PASS for the exact finite conditional note and frozen source in this packet.** No release, remote push, or submission was made by the reviewer. This is independent automated verification, not independent human peer review, an experimental measurement, or a claim of global compactification.

* Exact frozen author source: ccd070aaf6438e44adc2a183cf48f79ce1b03592b31e7e15e8b18883b5195946 (56116 bytes). Prior v1.0 packet: 963016a59c5b8631d1be7639b13db46db37b3a90b06bb498ffd0b5933a428c45; all 30 old members match byte-for-byte, including all 19 old Lean files.
* Exact manuscript: e5767d2915878da7faa3702269c5b3c537cf62930c7ca88189c33858d1e6b2cf. Exact PDF: cf7101b88626d01ebe87aabefec5ea0558b7ef102dcb4c0765ad6e7558013160 (200224 bytes, three pages). See the renderings and independent primary-source and paper review.
* Fresh topological compilation checked all 33 frozen Lean modules with warnings fatal, using Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The old and new author declaration lists contain 182+88=270 names (125+59=184 theorems). Beyond those lists, an independent environment walk by exact source-module ownership checked transitive axiom footprints for all 504 loaded project constants including generated declarations (365 theorem constants). Only Classical.choice, propext, Quot.sound occur; no local axioms, sorryAx, or native-decider trust. New source contains no unassessed result placeholders.
* Independently checked all concrete upper/lower bounds for both five-label fibers and ten labels, comparison of finite mixed inputs, actual singlet density/Born trace, and arbitrary finite reference as path × reference. See evidence/claim-map.md. For a literal complete POVM, reviewer/TotalMeasurement.lean explicitly places the spare orthogonal outcome in a hidden Kraus component of an existing label. It proves exact five- and ten-outcome normalization on every input, for the concrete attaining probes. Its 8 manually named additions include 5 theorems; all 19 loaded constants, including generated declarations, passed a separate axiom walk. This bridge is *not* counted among the 33 author modules or 184 author theorems.
* Scope: positive effects are represented by Kraus maps in a finite-dimensional complex space; PSD matrix square-root representation is standard background, not a new theorem claimed in the note. No need to observe colors or an unrecorded sector. Measuring individual targets and reinterpreting the spectral weights of a general mixed path are not justified. Quantum oracle identification literature predates this work; no general algorithm-priority claim.
* Contents: original/prior source ZIPs, exact manuscript/PDF, renders, independent residue check, source identities, clean compilation and complete axiom logs, reviewer proofs, scripts and SHA-256 manifest. Private research material is excluded.

## Replay with an existing pinned installation
Verify MANIFEST.sha256 using sha256sum -c. Extract the FW and FWNext directories from frozen/cumulative-v1.1-source.zip into source/. Set FIXEDLEAN to the directory containing lean-4.36.0-linux/ and the pinned mathlib4/ checkout with its matching dependency object cache. Start with a NEW EMPTY obj directory. From the packet directory:

    python3 script/recheck.py
    bash script/reviewer-replay.sh
    python3 script/summarize.py
    python3 script/compare_sources.py frozen/prior-v1.0-source.zip frozen/cumulative-v1.1-source.zip
    python3 script/residues.py

recheck.py replaces source/Gate.lean with the exact dynamically generated module auditor. Checks only write into this working copy, never into the pinned Mathlib cache. Retain a new working copy for each independent replay.
