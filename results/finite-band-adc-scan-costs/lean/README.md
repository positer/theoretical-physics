# Exact finite-batch recovery of a common band-energy shift
Lean 4.36.0 · mathlib4 commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## What the kernel checked

* `BandADC.angle_fixed_optimal` and `BandADC.angle_adaptive_optimal` classify **all real error radii**, not only inequalities for a proposed estimator. The former allows an arbitrary fixed K-by-n table of angles and per-batch offsets; the latter includes any strategy receiving all n integers together before choosing the next batch. The decoder is an arbitrary deterministic map from the integer transcript to one real estimate.
* At each chosen angle a the hardware reports the unwrapped integer floor of (theta + E(a) + known common scan offset + input error)/Delta. The unknown theta ranges over all reals. The known normalized energy image is exactly [0,W]. The two explicit range assumptions in the angular theorems are this statement in each direction. W=0 is included. `normalize_run` proves that subtracting a known band minimum m and increasing every scan offset by m leaves the entire noisy transcript identical, including subsequent decisions.
* With K,n positive and Delta>0, fixed optimal error is d + max{Delta/(Kn), Delta/K - W}/2. For adaptive measurements start at w1 = max{Delta/n, Delta-W}; iterate w -> max{w/(n+1), (w-W)/2} K-1 times; the optimal error is d+wK/2. The d term is exact both for errors selected independently from the same deterministic interval per read (arbitrary correlation permitted) and for just one shared unknown bias of absolute value at most d.
* Lower bounds use open subintervals which have a single real floor transcript. No assumption that a worst input attains the supremum on a half-open bin is made. Upper bounds construct periodic or posterior-dependent thresholds, lifting their needed energy levels to actual settings of the given E. The chosen offset convention reflects or translates an equivalent threshold grid; it does not introduce additional controls.
* This is an ideal scalar readout. It does not establish that a particular Hamiltonian has this energy image, give a laboratory calibration bound, identify topology or a relative gap, or verify stochastic-risk or infinite-menu claims. No novelty certification follows from Lean.

## Replay

With elan and git installed: from this directory run `lake update`, `lake exe cache get Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds Mathlib.Tactic.Linarith Mathlib.Tactic.Ring`, then `bash verify-lake.sh`. The package manifest pins mathlib and the Lean toolchain; the full dependency lock is mathlib's own `lake-manifest.json` at that commit. For the fixed-toolchain directory used on the cloud machine, run `LEAN_FIXED_ROOT=/absolute/path/to/lean-fixed-4.36 bash verify.sh` instead. Both scripts create a fresh subdirectory for project oleans.

`final-build.log` records the cloud clean compile. `Audit.lean` prints axioms for every source-authored named declaration. There are 12 substantive modules, one audit module, 60 named theorems, and 91 total explicitly authored declarations. All dependency sets were contained in {propext, Classical.choice, Quot.sound}. There is no proof placeholder or new axiom. Compiler-generated recursors/instances are not counted as source-authored declarations. The source digest manifest is SHA256SUMS.

## Related but distinct benchmarks
Goyal, [Scalar Quantization with Random Thresholds](https://arxiv.org/abs/1105.2062), gives a mean-squared random-threshold benchmark. Baraniuk et al., [Exponential decay of reconstruction error from binary measurements of sparse signals](https://arxiv.org/abs/1407.8246), analyze adaptive threshold selection in a sparse one-bit model. Neither is used as a formal premise here.

