# Formal claim-to-source map

Companion source: NTag exact fixed-channel qutrit package, Lean 4.36.0,
mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
The frozen source/replay archive SHA-256 is
e95d3f2dcee9ed457f032a7e98324a155a9cae952e9599fcfe16142c92cecfc4.
The source's clean replay records 15 units, 148 public declarations
(including 89 theorems), with only propext, Classical.choice, Quot.sound
in the standard transitive foundations. No proof-hole is assumed.

All declarations below are in namespace `NTag.Qutrit` unless specified.

| Manuscript statement | Exact declarations |
|---|---|
| Section 1: coefficient matrices, unit norm, channel amplitude and fixed filter model | `QutritReadout: amplitude, physicalScore`; `QutritEffect: pull, IsFilter, probs, filterScore`; `QutritPOVM: EnsembleScores` |
| Theorem 1: greatest (attained) element of every one of the three actual score sets | `QutritPOVM: arbitrary_filter_maxima` |
| Section 2: single-row score formula and diagonal Fourier identity | `QutritReadout: amplitude_identity, amplitude_phase, amplitude_transfer, physical_score`; `Qutrit: score, diag_parseval, score_eq` |
| No phase restriction on actual test | `QutritPhase: phase_score, has_phase, full_scores, qutrit_pure_test_maxima` |
| Lemma 1: defect bound on actual vectors | `QutritDefect: weighted_cauchy, residual_energy, split_residue, squared_defect`; `QutritPhysical: actual_defect, overlap_le` |
| Rank-one upper bound | `Qutrit: frob_one, score_upper1`; `QutritPhysical: one_upper` |
| Rank-two upper bound without normality or positivity assumption | `QutritRank: ker_unit, perp_frob, perp_overlap, two_trace, two_upper` |
| Rank-three upper bound by nonnegative subtraction | `QutritGate: three_upper` |
| Section 3: arbitrary fixed contraction detector and ensembles | `QutritEffect: filter_compress, phys_scaled, subnorm_bound, filter_bound`; `QutritPOVM: attain_filter` |
| Section 4: explicit normalized witnesses and lower bounds | `QutritWitness: oneIn, twoIn, threeIn, one_density, two_density, three_density, achieved`; `QutritGate: canonical_normalized, score_maxima`; `QutritPOVM: one_filter, one_filter_score` |
| Section 5: explicit 21-setting unitary finite average, both bath and reference indices | `QutritHardware: fourierU, fourierS, left_fourier_unitary, right_fourier_unitary, raw_fourier_density7`; `QutritRoot: root21, root21_pow, root21_star, root21_no`; `NTag.Flag: raw, avgMatrix, average_ref_entries`; `QutritRawGate: tag3, physicalOutput, physical_output_is_seven, density_as_matrices` |
| Actual matrix detector readout compared to identity, maximal score of all finite ensembles | `QutritRawGate: measure_branch, measure_physical, rawContrast, raw_score, RawScores, raw_all_measurements` |

The calculations in the text using trace preservation, spectral factorization
of effects and arbitrary density operators, the Helstrom half-trace-norm bridge,
and the Weyl-mixture comparison to existing literature are standard
paper-level explanations, not assertions that general CPTP, PSD spectral,
diamond norm or Helstrom APIs were formalized. The Lean core defines an
actual matrix output and Born readout at exactly the stated finite dimensions.

No claim is made about all maximizers, reference dimensions beyond three,
different prior probabilities, nonzero dynamical angle, unaveraged/flagged
settings, arbitrary bath coupling, device optimization, or laboratory hardware.

Primary-source checks:
- Sacchi, arXiv:quant-ph/0505183 (2005), Eqs. 17–19: known general Pauli-channel full-reference discrimination.
- Puzzuoli–Watrous, arXiv:1604.08197v2, Eq. 33: a different exact hierarchy for Werner–Holevo channels with a specified prior.
- Bae–Chruscinski, arXiv:1601.05522v2, Eqs. 7–8: established ancilla-restricted distinguishability.
- Li–Qiu, arXiv:0705.2549v1, Theorem 2: known perfect-discrimination criterion for generalized Pauli channels.

No priority or novelty certification.
