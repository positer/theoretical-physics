# Claim-to-certificate map — finite spectral note v1.0
The attached TeX/PDF are a separate finite technical note. All mathematical Lean sources are exact copies of checked files in the frozen finite-code package. Machine verification concerns those statements, not TeX syntax, publication rights, novelty, experimental hardware, or continuum physics.

Notation: manuscript b (integer boost strength) = Lean p (and b in QuadGauge); manuscript G=(a,b_metric;b_metric,d)=Device.a,b,d; manuscript h=Device.h; X=PulseLC.H; angular count J = P.J; k positive integer. G>=λI is QuadLC.lower. Post-DFT gain and observations are ClockLC.physical and PulseLC.Measured. Identifiers j and i in source may be frame and angular-sample indices respectively; fixed hardware is Mode c=(0,0),(1,0),(0,1).

| Claim / note section | exact declarations and modules (namespace-qualified) |
|---|---|
| Sec. 1: normalized finite Hermitian positive state | TwirlModel.lean: RetainedLC.State, lcEnergy, amplitude, integral, rotated. TwirlStates.lean: RetainedLC.pure_quadratic, pureState, pureState_entry. |
| Sec. 1 equation (1), exactly selected Fourier mode and signed DFT | TwirlRoot.lean: RetainedLC.cyclic_character_sum, narrow_dvd_iff; TwirlModel.lean: RetainedLC.rotated_unitary_entry. SignedLC.lean: SignedLC.signed_selection, unaliased, energy_delta, entry_cov, readout_cov. ClockGaugeRaw.lean: ClockLC.rawSample. |
| Sec. 1 factor (origins and gains), common finite state | ClockOrigins.lean: ClockLC.readout_origin, physical_cov. PulseRaw.lean: PulseLC.Device, Drift, raw_factor, raw_ratio, narrow. QuadRaw.lean: QuadLC.Drift, origin_polynomial, physical_factor, device_phase. |
| Sec. 2 three-frame exact | PulseRaw.lean: PulseLC.three_phase, raw_curvature; PulseDecode.lean: PulseLC.readX, actual_three_frame_decoder. |
| Sec. 3 quadratic exact stencil | QuadRaw.lean: QuadLC.stencil_angles, response, actual_pair. |
| Secs. 2–3 disk-to-phase estimate for true raw complex coefficients | PulseNoise.lean: PulseLC.disk_angle, relative_polar, six_angle_estimate; PulseNoiseEndpoint.lean: PulseLC.actual_noisy_readX. QuadNoise.lean: QuadLC.pert_phase, shared_lifts, joint_weights. |
| Sec. 3 explicit residual estimator / branch | QuadNoise.lean: QuadLC.readY_eq, measured_scalar; QuadAlias.lean: QuadLC.nearest_unique; QuadNearest.lean: QuadLC.data_nearest. |
| Sec. 4 matrix, u, and inverse from measured arrays | PulseNoiseEndpoint.lean: PulseLC.mid_noise, diff_noise, metric_noise_operator. QuadMatrix.lean: QuadLC.mat_difference, coercive_mag, lower_estimate, nonsingular, right_inverse, xy_error, actual_matrix_inverse. QuadEndpoint.lean: QuadLC.geometry, affine_h, five_frame_h. The endpoint's closedBound records nonzero concrete estimated determinant and Euclidean h error; its geometry proof also establishes the matrix and u component bounds. |
| Sec. 5 exact scalar alias on prefixes, fixed zero start | QuadAlias.lean: QuadLC.interp_head, interp_tail, fits_criterion, code_delta, grid_alias, four_code, four_alias, all_signs_period, chosen_alias. Shifted-window -2 fact already checked by response and computed coefficient in chosen_alias. |
| Sec. 5 same state, all raw coherences and receiver compensation | PulseGauge.lean: PulseLC.single_energy, amplitude_comp, raw_at_correct_origin, offdiag_witness, offdiag_zero_control_locked. QuadGauge.lean: QuadLC.mult_angle, origin_record, move_char, proper_move, raw_modular_gauge, equal_det. |
| Sec. 5 explicit finite bright state | PulseWitness.lean: PulseLC.six, state6, six_support, six_narrow, six_bright. six_bright proves nonzero at all times, not an arbitrary quantitative v floor. The all-ones angular matrix is the actual formal witness; no radial integral. |
| Sec. 5 final numerical π example | Explicit paper arithmetic illustrating the already proved general hypotheses; NOT a separate machine-checked named specialization. |
| Scope | No continuum Penrose/rough Laplacian/domain, Weyl analytic extrapolation, approximate phase models, arbitrary sources that change by frame, noise minimax, real-world mask realization, or novelty claim. |

Build reports: 27 units including QuadAudit.lean; 54 new named theorems in 7 substantive Quad modules. The 19 earlier modules are dependencies and not recounted. The original compilation logs are included, not generated from placeholders. New theorem transitive axiom audit uses only Classical.choice, Quot.sound and propext. Exact pinned toolchain and dependency manifest supplied. Binary caches excluded.

