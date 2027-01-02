# Finite five-frame preparation: Lean replay, version 1.5 addendum

This is the source and validation package for the *preparation cost* statements. See SCOPE.md for the theorem map and exclusions. No local project oleans are distributed.

**Requirements.** Lean 4.36.0 (release) and its compatible Mathlib checkout, commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842, including its normal package caches and the compiled Mathlib module Mathlib.RingTheory.RootsOfUnity.Complex. The two direct children of FIXED_ENV are named lean-4.36.0-linux and mathlib4. Standard Linux shell, Python 3, git and sha256sum are sufficient for the driver. No network or credentials are needed once those dependencies are installed.

**Complete replay:** unpack a fresh copy (no .olean files), change into it, then:

    FIXED_ENV=/absolute/path/to/pinned-environment bash replay-complete.sh

The first pass replays the 74-unit physical theorem closure (52 immutable predecessor units, 21 new mathematical units, one new audit). The second pass compiles 25 remaining units in the predecessor's declared 77-unit validation set, using only the outputs of that same new first pass. This yields 99 distinct units, each rebuilt once from source. For just the 74-unit proof closure, run the following instead in a fresh unpack:

    FIXED_ENV=/absolute/path/to/pinned-environment bash replay.sh
    python3 audit.py

The two manifests sources.SHA256SUMS and cumulative.SHA256SUMS cover 74 and 99 Lean files respectively. The 77 byte-identical predecessor files are independently fingerprinted by v14-77.SHA256SUMS. Their order v14-77-units.txt is copied byte-for-byte from the public predecessor distribution's sparse-v14-order.txt. Public predecessor DOI: 10.5281/zenodo.25890151. Full predecessor source ZIP SHA256: 47e460ae09305e43f550369e82b4f053373ff1e87d0f48718b5732ad4e91eaa7. This addendum does not modify or reevaluate precedence claims about the earlier version. The original author/editor and rights notice is retained unchanged.

**Verification evidence.** The 239 explicit named declarations (151 theorems) are listed in declarations.tsv; Gate.lean additionally queries the inherited positive state constructor and physical-spectrum theorem. audit.py matches each query with its actual kernel dependency report, rejecting all but propext, Classical.choice, Quot.sound. Source scans for placeholders or unsafe escape markers supplement, rather than replace, the kernel check. Validated log files and digests are under validated-logs, separate from newly generated logs. Tactic/style linter messages are not mathematical hypotheses. A successful build of this finite mathematical result does not amount to physical validation, human peer review or a proof for a different model.

Location map: all .lean modules at package root. Start with OneBand5, PairDevice5, PairReceipt5, Trace5, then ModelExtras5. Use expected_names.txt as the list of axiom queries; the historical explicit checks remain in CalAudit, SparseAudit and SparseFullAudit.
