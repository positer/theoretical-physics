# Dimension-resolved qutrit contrast at the positive rotation resonance
This is an extension of the source for the fixed Fourier-device technical note (Zenodo 10.5281/zenodo.25865823). The 14 legacy NTag modules, AuditQutrit.lean and checked-declarations.tsv are byte-identical to that source. Sixteen new mathematical modules and an independent declaration-list audit extend its operational model to **R=+2π/3**. The intended physical parameter is a probability **0≤p≤1**.

**What is optimized.** The qutrit target sends a pure coefficient array to the identity branch with probability 1−p and to the branch with diagonal rotation exp(−iR),1,exp(iR) with probability p. The comparison instrument is the old, actual finite 21-setting Fourier device evaluated as density matrices, not independent estimates of its Kraus terms. On both devices we use the same finite normalized ensemble and the same contractive finite-row single-outcome detector on qutrit × reference. The contrast is the signed difference of two Born probabilities. The result is an attained greatest element (upper bound *and* witnesses); it is not an equal-prior success probability. With finite-dimensional spectral decomposition, ensembles and finite-row contraction detectors give mixed inputs and arbitrary effects, but that representation equivalence and the identification with a diamond norm are not formalized here.

**The law.** For 0≤p<1/3 put t=1/3−p and c=√(4/9+2t+3t²). For reference dimension 1,2,3 respectively:
- e1=max(2/3,1/6+c/2,4/9+t);
- e2=max(1/3+c/2,11/18+t);
- e3=1−p, and e1<e2<e3.
When 1/3≤p≤1 all nonempty finite reference dimensions give exactly 2/3. The two transitions are tA=(2√6−3)/9 and tB=(2√3−1)/9. For e1 the three listed terms win in order; for e2 the two listed terms switch at tB. Equal adjacent terms tie at either transition. At p=0 the values reduce to 7/9, 17/18, 1, agreeing with the earlier identity-target certificate; this does not identify different nonzero rotation angles.

**Machine-checked chain.** All new declarations below are in NTag.Qutrit.Res (module filenames have a matching NRes prefix).
- `NResRotation.lean`: `exp_at_res`, rotation_matrix; `NResRange.lean`: `branch_scaled`, target_phase; `NResEnd.lean`: `trueContrast`, TrueScores, equivalent: the actual R, global phase and finite measurement law.
- `NResPhysical.lean`: `actual_eq`, single_eq, mass_bounds and the three original witnesses; `NResFilter.lean`: `compression`, filter_lift; `NResLift.lean`: `subnorm`, lift_max: common detector and normalized ensemble without a rank-one assumption on all competitors.
- `NResAlg.lean`: `det_pos`, `NResPoly.lean`: `det_normal`, `NResSpectrum.lean`: `cap_psd`, `NResQuad.lean`: `form_cap`: exact characteristic polynomial on the simplex, convex reduction to three support points, Mathlib Hermitian spectral bound and a homogeneous, complex diagonal quadratic-form bound.
- `NResTwo.lean`: `one_pure_upper` and two_pure_upper; `NResPairCore.lean`: `pair_x` and pair_norm; `NResAttain.lean`: `form_pair` and pair_value; `NResGate.lean`: `all_max`: operational lower and upper bounds actually meet, including the unrestricted **rank-two** optimizer.
- `NResRange.lean`: `hierarchy`, flat; `NResEnd.lean`: `below`, above, displays; `NResSwitch.lean`: `switches` and `NResBranches.lean`: `matching_at_switches`/regimes: full statistics, hierarchy, flat branch and switching.
These statements do not claim classification of all maximizers, general-angle formulas, a diamond-norm equivalence, optimizer uniqueness, new complexity metrics, real laboratory performance, or literature priority. Angle-jitter inequalities/derivatives, if discussed elsewhere, are not among the Lean-checked endpoints of this archive.

**Reproduce.** Use the official Lean 4.36.0 release and the exact Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842, and the included lockfile. Project objects are built from text into an empty temporary project build directory; prior Mathlib standard dependency cache is allowed. Run:
```sh
FIXED_ENV=/absolute/pinned-environment ./replay-resonance.sh >my-replay.log 2>&1
python3 check-resonance.py my-replay.log
```
#10's original README and replay/audit tools still describe the *prior theorem only*. For this addendum use the resonance-specific scripts. SHA256SUMS-resonance covers the bundled sources, audit lists, scripts and frozen logs; there are no .olean files in this archive.
