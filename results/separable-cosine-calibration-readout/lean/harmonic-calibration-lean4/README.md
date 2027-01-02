# Calibrated distinguishability of two-harmonic bands — Lean 4
This standalone package verifies a deterministic identifiability result, not a statement about the exact band structure of a given microscopic Hamiltonian. There is no stochastic sampling model. Jointly correlated errors, arbitrary unknown positive gains, real offsets, phase translations, and independent axis swaps are allowed under both labels; coordinate reflections are absorbed by the cosine phase identity. The radius of each pointwise error is proportional to the **true continuous** half-width, not the observed range on a finite grid.

## Pinned environment and reproduction
Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. With elan and Lake, from this folder:

    lake update
    lake exe cache get
    LEAN_BIN=lean lake env bash check.sh

The recorded run used the same official Lean binary, fixed Mathlib snapshot and its pinned dependencies, and supplied the corresponding prebuilt-library search paths to `check.sh`. This direct check rebuilds the project files rather than accepting their cached versions. It uses `-DwarningAsError=true` and a separate build-output folder. `verification.txt` contains its full console output; `Audit.lean` invokes `#print axioms` on each named project definition/theorem (not on generated constructors or recursors). No project-specific axioms or unfinished proofs. Neither a PDF check nor a peer review is implied.

## Theorem map (all in namespace `BandCal`)
| File | Statement and witnesses |
|---|---|
| Core | Exact common-transcript tube criterion `tubes` with unequal radii (explicit lower-envelope intersection witness); rearrangement `pair_sort`; scalar inequality `sum_bound`; real angle witness `one_angle`. |
| Model | `extrema` proves the gain is the actual continuous half-width. `exact`, `exact_decoder`: for 1/2 ≤ q ≤ p ≤ 1 and η ≥ 0, arbitrary calibrations admit a common full trace iff (p−q)/(p+q) ≤ η. At equality the stronger harmonic is canceled by gains q and p. Uniform binary correct decoding holds exactly below the threshold; no algorithmic runtime assertion. |
| Grid | `sinusoid`, `width_pair`: true difference harmonic from complex polar form. `grid_threshold`: Cartesian reads at angular positions with exact directional half-width γ; uses both a guaranteed directional spread and an attaining orientation with a centering constant. |
| Regular | `near_sample`, `half_cos_upper`, `reduce_sample`: nearest-integer rounding, odd multiple of a half-step, and reduction to actual Fin N grid indices, respectively. |
| Parity | `width_even`, `width_odd`, `regular_threshold`: true regular N×N grid, N≥2, threshold γ(N)(p−q)/(p+q); γ(N)=cos(π/N) for even N and (1+cos(π/N))/2 for odd N. Includes N=2. |
| Cross | `cross_threshold`, `cross_decoder`: one row and one column through the same angular index, counting their intersection once. Threshold γ(p−q)/2. Necessity bounds two independently realizable axis spreads. Attainment uses equal gains and flips the phase on the second axis so one offset centers both arms. `grid_decoder` records the strict coordinate-product threshold. |
| Examples | `cross_count`: Nat.card of the cross at Fin N is 2N−1; `example_grid`, `example_cross`: p=3/4, q=2/3, N=3 give 3/68 (nine settings) and 1/32 (five settings); `axis_reflect`; `gamma_two`. |
| Calibration | `fixed_threshold`: if gains are fixed and equal, continuum threshold p−q. `absolute_floor`: arbitrary nonzero absolute error floor and unrestricted gains allow a common zero trace. Not applied to relative-error experiments or finite grids. |
| Compact | `compact_extrema`, `reduce_phase`, `compact_width`: nonempty compact set of **actual circle points** (cos(xᵢ), sin(xᵢ)) realizes γ, the minimum directional half-spread computed over all phase directions. Does not assume a continuous lift of circle angles. `compact_grid_threshold`. |
| Results | `compact_grid_decoder`, `compact_cross_decoder`, `regular_cross_threshold`, `regular_gamma_actual`: application to compact angular sensors and finite regular meshes, uniqueness of the geometric half-width. The complete circle has γ=1 (`full_width`, `full_gamma_actual`). Continuum and 4×4 numerical constants in `example_full`, `example_four`. |
| Audit | Exhaustive per-named-statement audit of project axioms. |

## Boundaries
The term “uniform” refers only to the stated nuisance family and pointwise error bound. No finite binary decoder is asserted to be computationally efficient. There is no optimality claim among arbitrary five-site or adaptive designs. The grid and cross use complete Cartesian data and a common angular anchor, respectively. This formalization contains no QWZ eigenvalue derivation, first-shell approximation error, finite-lattice saddle theorem, observational noise model, or microscopic calibration claim. Independent cold review and manuscript novelty checks are external to Lean.
