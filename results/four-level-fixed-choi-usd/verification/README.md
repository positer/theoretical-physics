# Reproducibility

**Scope.** Fixed dimension four, fixed normalized maximally entangled probe, positive-definite three-parent Gram with equal edge moduli and nonreal cycle. Two and three ordered distinct-label slots; six labels plus inconclusive, unrestricted joint positive measurements. This is a mathematical statement, not a hardware experiment.

**Inputs.** Official Linux x86_64 Lean 4.36.0 (binary SHA and commit in `lean/lock/toolchain.txt`); mathlib at the recorded commit, eight dependency lock entries in `lean/lock/lake-manifest-mathlib.json`, 2,742 official module cache keys. From the result root run `sha256sum -c SHA256SUMS`. The 28 source files match the original formal freeze SHA-256 `41eaa999b629eba3b215449d0df094c0d7c6ea85dcd4bbf8f0f74c0ca638a974` byte-for-byte; the latter digest identifies the original archive, not this differently packaged tree.

**Fresh replay.** Install the official [Lean 4.36.0 release](https://github.com/leanprover/lean4/releases/tag/v4.36.0). Set LEAN_HOME to the absolute extracted directory containing bin/lean and bin/leantar. From this result's root directory:
```sh
export RESULT="$PWD"
export LEAN_HOME=/absolute/path/to/lean-4.36.0-linux
export CACHE_BUILD_ROOT="$(mktemp -d)"
(cd "$CACHE_BUILD_ROOT" && python3 "$RESULT/lean/cache-restore.py")
bash "$RESULT/lean/replay.sh"
python3 "$RESULT/verification/exact_example.py"
(cd "$RESULT/lean" && sha256sum -c ../verification/lean-source-sha256.txt)
```
Cache restore needs Internet access to the public mathlib cache and disk space for the dependency closure. Use a writable checkout. The Lean script writes fresh logs under lean/replay/.

**Verification.** 27 modules plus Audit.lean. Two full replays including independent cold replay: 28/28 exit 0. verification/axioms.txt records 100 explicitly named declarations. Only standard propext, Classical.choice and Quot.sound were reported. No human peer review or preprint submission is implied. Essential endpoints: Nielsen.Integrate.operationalOfSpectrum, Nielsen.Integrate.actualFixedFourReversal, Nielsen.Integrate.fixedFourOperationalReversal_iff. The Python example checks rational Gram principal minors and strict inequalities using rational bounds on √3. It illustrates the general kernel theorem; it does not replace it.

**Reading route.** D4, Lift, OpenLift give a local realization by two Pauli blocks; ArcFour through DeviceMain construct paired spectra. Measurement through CyclicOperational and the phase modules supply actual POVM optimality; Integrate, Nec and FixedIff connect the results. See lean/replay.sh for exact dependency order.
