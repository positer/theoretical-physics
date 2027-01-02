import Cal40Factor
import Cal40Lower
import Cal40Risk
import Cal40Upper
import CalAudit
import CalAuthorModel
import CalBandUpper
import CalBlock
import CalBlockEnergy
import CalBlockRead
import CalBlockSpectrum
import CalDFTPhase
import CalDiskCore
import CalGeneral
import CalGeneralSpec
import CalObsSection
import CalPhaseBand
import CalRegWorld
import CalRegistered
import CalShearBase
import CalShearRecord
import CalStar
import CalWholeGap
import CalWholeSpectrum
import ClockEndpoint
import ClockGauge
import ClockGaugeRaw
import ClockOrigins
import DFT5
import Endpoint
import FiniteDevice
import Gate
import Instrument5
import ModelExtras5
import OneBand5
import Opt5
import PairDevice5
import PairEnd5
import PairFourier5
import PairGeom5
import PairKKT5
import PairReceipt5
import PairScalar5
import PairSupport5
import PairUnique5
import PairWitness5
import PhaseAll5
import PhaseLC
import PhaseLower5
import Physical5
import PulseDecode
import PulseGauge
import PulseNoise
import PulseNoiseEndpoint
import PulseRaw
import PulseUpper
import PulseWitness
import QuadAlias
import QuadEndpoint
import QuadMatrix
import QuadNearest
import QuadNoise
import QuadRaw
import RawCarriers
import RawCircle
import RawDisk
import RawGrid
import RawInstrument
import RawPhysicalUpper
import RawRecord
import RawSchedule
import RawStar
import RawState
import Readback
import Root5
import SigData
import SignedLC
import SparseActive
import SparseAllMasks
import SparseAudit
import SparseCert
import SparseCollision
import SparseDualCert
import SparseFour
import SparseFullAudit
import SparseGauge
import SparseInterp
import SparseJointRead
import SparseLower
import SparsePrimalTable
import SparseThreshold
import SparseWeights
import SwitchLower
import SwitchModel
import SwitchPhysical
import Trace5
import TwirlModel
import TwirlRoot
import TwirlStates
#print axioms CalShear.known40
#print axioms CalShear.D40
#print axioms CalShear.loaded
#print axioms CalShear.F40
#print axioms CalShear.Can40
#print axioms CalShear.read40Pair
#print axioms CalShear.whole_read_phys
#print axioms CalShear.forty_full_to_obs
#print axioms CalShear.selectedRead
#print axioms CalShear.unit_observed
#print axioms CalShear.band_observed
#print axioms CalShear.Blocks
#print axioms CalShear.Label
#print axioms CalShear.emb
#print axioms CalShear.emb_at
#print axioms CalShear.supp
#print axioms CalShear.block
#print axioms CalShear.kernel
#print axioms CalShear.block_herm
#print axioms CalShear.block_quad
#print axioms CalShear.blocksum
#print axioms CalShear.blockState
#print axioms CalShear.ax1
#print axioms CalShear.ax2
#print axioms CalShear.angular
#print axioms CalShear.spinB
#print axioms CalShear.signedL
#print axioms CalShear.radialB
#print axioms CalShear.gapB
#print axioms CalShear.actual_blocks_device
#print axioms CalShear.baxis
#print axioms CalShear.defaultL
#print axioms CalShear.freq
#print axioms CalShear.sgn
#print axioms CalShear.cfun
#print axioms CalShear.whole
#print axioms CalShear.narrowB
#print axioms CalShear.gap_of_whole
#print axioms CalShear.dsplit
#print axioms CalShear.forward_bright
#print axioms CalShear.posB
#print axioms CalShear.negc
#print axioms CalShear.filter
#print axioms CalShear.blockSpectrum
#print axioms CalShear.cstar
#print axioms CalShear.select
#print axioms CalShear.block_formula
#print axioms CalShear.root_eq
#print axioms CalShear.root_phase
#print axioms CalShear.radial_synthesis
#print axioms CalShear.split_budget
#print axioms CalShear.band_disks
#print axioms CalShear.blockDevice
#print axioms CalShear.general_formula
#print axioms CalShear.sval
#print axioms CalShear.spos
#print axioms CalShear.fullSpec
#print axioms CalShear.general_forward
#print axioms CalShear.general_spectrum
#print axioms CalShear.gener_selected
#print axioms CalShear.cfun_sval
#print axioms CalShear.coeff
#print axioms CalShear.synth
#print axioms CalShear.coeff_bound
#print axioms CalShear.direct_exact
#print axioms CalShear.knownGain
#print axioms CalShear.feasible
#print axioms CalShear.achievable
#print axioms CalShear.mn
#print axioms CalShear.c1
#print axioms CalShear.direct
#print axioms CalShear.known_reduction
#print axioms CalShear.drift
#print axioms CalShear.C
#print axioms CalShear.diag_truth
#print axioms CalShear.C_bound
#print axioms CalShear.conj_cis
#print axioms CalShear.sectionObs
#print axioms CalShear.arc_small
#print axioms CalShear.section_world
#print axioms CalShear.exact_iff
#print axioms CalShear.known_exact_small
#print axioms CalShear.known_jump
#print axioms CalShear.dev
#print axioms CalShear.read_base
#print axioms CalShear.diag_base
#print axioms CalShear.hrow
#print axioms CalShear.angle
#print axioms ClockLC.boost
#print axioms ClockLC.dot_boost
#print axioms ClockLC.clockRead
#print axioms ClockLC.clockRow
#print axioms ClockLC.clockDecode
#print axioms ClockLC.two_clock_signed_decoder
#print axioms ClockLC.star_cis
#print axioms ClockLC.diagState
#print axioms ClockLC.retime
#print axioms ClockLC.compensated_amplitude
#print axioms ClockLC.compensated_base
#print axioms ClockLC.originGauge
#print axioms ClockLC.angleGauge
#print axioms ClockLC.gauge_angle_identity
#print axioms ClockLC.one_clock_gauge
#print axioms ClockLC.raw_entry_gauge
#print axioms ClockLC.commute_mask_rot
#print axioms ClockLC.rawSample
#print axioms ClockLC.full_raw_one_clock_gauge
#print axioms ClockLC.reorigin
#print axioms ClockLC.physical
#print axioms ClockLC.base
#print axioms ClockLC.calibration
#print axioms ClockLC.entry_origin
#print axioms ClockLC.readout_origin
#print axioms ClockLC.physical_cov
#print axioms ClockLC.four
#print axioms ClockLC.pure_four
#print axioms ClockLC.physical_four
#print axioms SignedLC.Table
#print axioms SignedLC.axes
#print axioms SignedLC.pairRead
#print axioms SignedLC.decode
#print axioms SignedLC.readings
#print axioms SignedLC.finite_signed_decoder
#print axioms PhaseLC.Mode
#print axioms PhaseLC.Disp
#print axioms PhaseLC.quad
#print axioms PhaseLC.bil
#print axioms PhaseLC.energy
#print axioms PhaseLC.enGap
#print axioms PhaseLC.shift_energy
#print axioms PhaseLC.rhoHat
#print axioms PhaseLC.rho_shift
#print axioms PhaseLC.dotDisp
#print axioms PhaseLC.translated
#print axioms PhaseLC.translated_entry
#print axioms PhaseLC.rho_translate
#print axioms PhaseLC.bil_neg
#print axioms PhaseLC.dot_neg
#print axioms PhaseLC.physicalRaw
#print axioms PhaseLC.finite_device
#print axioms PhaseLC.finite_halfSum
#print axioms PhaseLC.axis1
#print axioms PhaseLC.axis2
#print axioms PhaseLC.diagonal_step
#print axioms PhaseLC.invert_metric
#print axioms PhaseLC.cis
#print axioms PhaseLC.cis_add
#print axioms PhaseLC.cis_norm
#print axioms PhaseLC.cis_ne
#print axioms PhaseLC.cis_euler
#print axioms PhaseLC.cis_mul_neg
#print axioms PhaseLC.cis_neg_mul
#print axioms PhaseLC.mix
#print axioms PhaseLC.mix_sum
#print axioms PhaseLC.raw
#print axioms PhaseLC.halfSum
#print axioms PhaseLC.C
#print axioms PhaseLC.physical_halfSum
#print axioms PhaseLC.D
#print axioms PhaseLC.balanced_difference
#print axioms PhaseLC.initial_ratio
#print axioms PhaseLC.control_shift
#print axioms PhaseLC.quadrature
#print axioms PhaseLC.quadrature_exact
#print axioms PhaseLC.angle_quotient
#print axioms PhaseLC.det_exact
#print axioms PhaseLC.C_bound
#print axioms PhaseLC.sin_pair_bound
#print axioms PhaseLC.phase_pair_bound
#print axioms PhaseLC.raw_pair_bound
#print axioms PhaseLC.raw_half_error
#print axioms PulseLC.readX
#print axioms PulseLC.readRow
#print axioms PulseLC.decode
#print axioms PulseLC.actual_three_frame_decoder
#print axioms PulseLC.affineAt
#print axioms PulseLC.addV
#print axioms PulseLC.vel
#print axioms PulseLC.single_energy
#print axioms PulseLC.amplitude_comp
#print axioms PulseLC.raw_at_correct_origin
#print axioms PulseLC.affine_sum
#print axioms PulseLC.fixed_control_all_times
#print axioms PulseLC.affine_interpolant
#print axioms PulseLC.two_frame_full_raw_gauge
#print axioms PulseLC.atoms
#print axioms PulseLC.offdiag_witness
#print axioms PulseLC.offdiag_zero_control_locked
#print axioms PulseLC.diagonal_witness
#print axioms PulseLC.offdiag_SPD
#print axioms PulseLC.disk_angle
#print axioms PulseLC.relative_polar
#print axioms PulseLC.Six
#print axioms PulseLC.pick
#print axioms PulseLC.cur6
#print axioms PulseLC.err6
#print axioms PulseLC.pick_actual
#print axioms PulseLC.form_div
#print axioms PulseLC.form_sq
#print axioms PulseLC.cur6_scale
#print axioms PulseLC.coherent_angles
#print axioms PulseLC.sixAll
#print axioms PulseLC.sixPair
#print axioms PulseLC.eight_weights
#print axioms PulseLC.polar6
#print axioms PulseLC.cur6_polar
#print axioms PulseLC.six_angle_estimate
#print axioms PulseLC.actual_noisy_readX
#print axioms PulseLC.mid_noise
#print axioms PulseLC.diff_noise
#print axioms PulseLC.metric_noise_operator
#print axioms PulseLC.Device
#print axioms PulseLC.Drift
#print axioms PulseLC.org
#print axioms PulseLC.ang
#print axioms PulseLC.sgn
#print axioms PulseLC.raw
#print axioms PulseLC.bg
#print axioms PulseLC.originPhase
#print axioms PulseLC.drift_affine
#print axioms PulseLC.H
#print axioms PulseLC.narrow
#print axioms PulseLC.raw_factor
#print axioms PulseLC.sample_ratio
#print axioms PulseLC.gainLaw
#print axioms PulseLC.deltaPhase
#print axioms PulseLC.Measured
#print axioms PulseLC.rat
#print axioms PulseLC.curvature
#print axioms PulseLC.raw_ratio
#print axioms PulseLC.three_phase
#print axioms PulseLC.raw_curvature
#print axioms PulseLC.recovered_entries
#print axioms PulseLC.six
#print axioms PulseLC.spin6
#print axioms PulseLC.ψ6
#print axioms PulseLC.ψ6_sq
#print axioms PulseLC.ψ6_norm
#print axioms PulseLC.state6
#print axioms PulseLC.wm
#print axioms PulseLC.six_support
#print axioms PulseLC.six_narrow
#print axioms PulseLC.six_bright
#print axioms QuadLC.period_cis
#print axioms QuadLC.cis_same
#print axioms QuadLC.fits
#print axioms QuadLC.ipol
#print axioms QuadLC.interp_head
#print axioms QuadLC.interp_tail
#print axioms QuadLC.fits_criterion
#print axioms QuadLC.enc
#print axioms QuadLC.coeff
#print axioms QuadLC.code_delta
#print axioms QuadLC.grid_alias
#print axioms QuadLC.binary
#print axioms QuadLC.four_code
#print axioms QuadLC.four_alias
#print axioms QuadLC.all_signs_period
#print axioms QuadLC.chosen_alias
#print axioms QuadLC.nearest_unique
#print axioms QuadLC.Reads
#print axioms QuadLC.av
#print axioms QuadLC.As
#print axioms QuadLC.Bs
#print axioms QuadLC.Ds
#print axioms QuadLC.Us
#print axioms QuadLC.hol
#print axioms QuadLC.closedBound
#print axioms QuadLC.axesSide
#print axioms QuadLC.geometry
#print axioms QuadLC.affine_h
#print axioms QuadLC.five_frame_h
#print axioms QuadLC.mag
#print axioms QuadLC.mag_pos
#print axioms QuadLC.mag_sq
#print axioms QuadLC.mag_zero_iff
#print axioms QuadLC.mag_inner
#print axioms QuadLC.mag_add
#print axioms QuadLC.mag_neg
#print axioms QuadLC.mat_difference
#print axioms QuadLC.lower
#print axioms QuadLC.coercive_mag
#print axioms QuadLC.lower_estimate
#print axioms QuadLC.nonsingular
#print axioms QuadLC.right_inverse
#print axioms QuadLC.xy_error
#print axioms QuadLC.actual_matrix_inverse
#print axioms QuadLC.arg_cis_unbounded
#print axioms QuadLC.data_nearest
#print axioms QuadLC.pert_phase
#print axioms QuadLC.bright
#print axioms QuadLC.noise
#print axioms QuadLC.shared_lifts
#print axioms QuadLC.stencil_mul
#print axioms QuadLC.joint_weights
#print axioms QuadLC.readY
#print axioms QuadLC.estimate
#print axioms QuadLC.readY_eq
#print axioms QuadLC.measured_scalar
#print axioms QuadLC.Drift
#print axioms QuadLC.qorg
#print axioms QuadLC.qang
#print axioms QuadLC.pol
#print axioms QuadLC.origin_polynomial
#print axioms QuadLC.sign
#print axioms QuadLC.measure
#print axioms QuadLC.physical_factor
#print axioms QuadLC.unit
#print axioms QuadLC.unit_mul
#print axioms QuadLC.unit_div
#print axioms QuadLC.unit_cis
#print axioms QuadLC.unit_pos
#print axioms QuadLC.R
#print axioms QuadLC.relLaw
#print axioms QuadLC.traj
#print axioms QuadLC.device_phase
#print axioms QuadLC.stencil
#print axioms QuadLC.delta
#print axioms QuadLC.cube_cis
#print axioms QuadLC.stencil_angles
#print axioms QuadLC.response
#print axioms QuadLC.stencil_local
#print axioms QuadLC.actual_pair
#print axioms RawSection.e1
#print axioms RawSection.e2
#print axioms RawSection.negm
#print axioms RawSection.parallel
#print axioms RawSection.cross
#print axioms RawSection.offs
#print axioms RawSection.absolute
#print axioms RawSection.specDrift
#print axioms RawSection.spec_gain
#print axioms RawSection.spec_phase
#print axioms RawSection.spec_target
#print axioms RawSection.bright_carrier
#print axioms RawSection.circle_rep
#print axioms RawSection.rep_phasor
#print axioms RawSection.circle_shift_near
#print axioms RawSection.star_metric
#print axioms RawSection.arc_disk
#print axioms RawSection.scaled_disk
#print axioms RawSection.common_pair
#print axioms RawSection.expectBase
#print axioms RawSection.star_narrow
#print axioms RawSection.all_star_base
#print axioms RawSection.hardware
#print axioms RawSection.line
#print axioms RawSection.band
#print axioms RawSection.Control
#print axioms RawSection.Band
#print axioms RawSection.Full
#print axioms RawSection.trim
#print axioms RawSection.refc
#print axioms RawSection.c2
#print axioms RawSection.b1
#print axioms RawSection.project
#print axioms RawSection.decomp
#print axioms RawSection.orient
#print axioms RawSection.carrier
#print axioms RawSection.constant
#print axioms RawSection.sectionY
#print axioms RawSection.project_section
#print axioms RawSection.RawFeasible
#print axioms RawSection.FullCan
#print axioms RawSection.expand
#print axioms RawSection.expand_at
#print axioms RawSection.full_to_reduced
#print axioms RawSection.full_can_upper
#print axioms RawSection.physical_reduction
#print axioms RawSection.attainable_raw_upper
#print axioms RawSection.Tag
#print axioms RawSection.mkY
#print axioms RawSection.trueCenter
#print axioms RawSection.full_fibre_disk
#print axioms RawSection.readback
#print axioms RawSection.actualS
#print axioms RawSection.obsS
#print axioms RawSection.CanS
#print axioms RawSection.same_codes
#print axioms RawSection.schedule_true
#print axioms RawSection.schedule_reduction
#print axioms RawSection.starDevice
#print axioms RawSection.star_base_bright
#print axioms RawSection.support
#print axioms RawSection.V
#print axioms RawSection.ket
#print axioms RawSection.outer
#print axioms RawSection.g0
#print axioms RawSection.g4
#print axioms RawSection.g1
#print axioms RawSection.g5
#print axioms RawSection.g2
#print axioms RawSection.g6
#print axioms RawSection.g3
#print axioms RawSection.g7
#print axioms RawSection.K
#print axioms RawSection.K_herm
#print axioms RawSection.K_trace
#print axioms RawSection.qform
#print axioms RawSection.outer_nonneg
#print axioms RawSection.K_positive
#print axioms RawSection.starState
#print axioms SignedLC.character
#print axioms SignedLC.multiplier_on_character
#print axioms SignedLC.shift_selector
#print axioms SignedLC.arg_cis
#print axioms SignedLC.linearRead
#print axioms SignedLC.readout_linear
#print axioms SignedLC.coordinate_reads
#print axioms SignedLC.inverseMetric
#print axioms SignedLC.inverse_metric_exact
#print axioms SignedLC.weighted
#print axioms SignedLC.weighted_entry
#print axioms SignedLC.signed_avg_entry
#print axioms SignedLC.y
#print axioms SignedLC.signed_selection
#print axioms SignedLC.exactMask
#print axioms SignedLC.unaliased
#print axioms SignedLC.metric
#print axioms SignedLC.torVec
#print axioms SignedLC.row
#print axioms SignedLC.energy_delta
#print axioms SignedLC.entry_cov
#print axioms SignedLC.readout
#print axioms SignedLC.readout_cov
#print axioms SignedLC.phase_ratio
#print axioms SignedLC.mid
#print axioms SignedLC.diff
#print axioms SignedLC.mid_recovers_column
#print axioms SignedLC.diff_recovers_holonomy_image
#print axioms SignedLC.metric_axes
#print axioms SignedLC.unwrapped_unique
#print axioms SwitchLC.balls_meet
#print axioms SwitchLC.lattice_lower
#print axioms SwitchLC.amp
#print axioms SwitchLC.qa
#print axioms SwitchLC.qb
#print axioms SwitchLC.qd
#print axioms SwitchLC.silent
#print axioms SwitchLC.silent_obs
#print axioms SwitchLC.silent_good
#print axioms SwitchLC.local_lower
#print axioms SwitchLC.exact_small
#print axioms SwitchLC.driftFlag
#print axioms SwitchLC.pair_jump
#print axioms SwitchLC.jump_lower
#print axioms SwitchLC.Obs
#print axioms SwitchLC.code
#print axioms SwitchLC.phase
#print axioms SwitchLC.obs
#print axioms SwitchLC.Good
#print axioms SwitchLC.Near
#print axioms SwitchLC.Can
#print axioms SwitchLC.ext
#print axioms SwitchLC.aa
#print axioms SwitchLC.bb
#print axioms SwitchLC.pr
#print axioms SwitchLC.principal_lift
#print axioms SwitchLC.principal_small
#print axioms SwitchLC.pr_shift
#print axioms SwitchLC.raw_angles
#print axioms SwitchLC.newD
#print axioms SwitchLC.oldD
#print axioms SwitchLC.weights
#print axioms SwitchLC.new_upper
#print axioms SwitchLC.old_upper
#print axioms SwitchLC.actual
#print axioms SwitchLC.true_phase
#print axioms SwitchLC.wrap
#print axioms SwitchLC.unwrap
#print axioms SwitchLC.cost
#print axioms SwitchLC.dec
#print axioms SwitchLC.read
#print axioms SwitchLC.measured
#print axioms SwitchLC.physical_inverse
#print axioms RetainedLC.Basis
#print axioms RetainedLC.Kernel
#print axioms RetainedLC.Mask
#print axioms RetainedLC.State
#print axioms RetainedLC.lcEnergy
#print axioms RetainedLC.amplitude
#print axioms RetainedLC.integral
#print axioms RetainedLC.rotated
#print axioms RetainedLC.rotated_unitary_entry
#print axioms RetainedLC.rotated_entry
#print axioms RetainedLC.avg
#print axioms RetainedLC.avg_entry
#print axioms RetainedLC.avg_finset
#print axioms RetainedLC.avg_scale
#print axioms RetainedLC.finite_selection
#print axioms RetainedLC.lc_detector_selection
#print axioms RetainedLC.lc_narrow_support
#print axioms RetainedLC.bandlimited_mask
#print axioms RetainedLC.zeta
#print axioms RetainedLC.zeta_primitive
#print axioms RetainedLC.zeta_power_character
#print axioms RetainedLC.cyclic_character_sum
#print axioms RetainedLC.narrow_dvd_iff
#print axioms RetainedLC.pure_quadratic
#print axioms RetainedLC.pureState
#print axioms RetainedLC.pureState_entry
#print axioms S5.I
#print axioms S5.Mask
#print axioms S5.active
#print axioms S5.count
#print axioms S5.pick
#print axioms S5.idx
#print axioms S5.a
#print axioms S5.b
#print axioms S5.c
#print axioms S5.d
#print axioms S5.row
#print axioms S5.sign
#print axioms S5.col
#print axioms S5.obj
#print axioms S5.valA
#print axioms S5.valB
#print axioms S5.pos
#print axioms S5.certificate
#print axioms S5.evalR
#print axioms S5.evalpos
#print axioms S5.root_eq
#print axioms S5.E
#print axioms S5.Eunit
#print axioms S5.Eadd
#print axioms S5.u
#print axioms S5.v
#print axioms S5.Etable
#print axioms S5.wsum
#print axioms S5.rk
#print axioms S5.gj
#print axioms S5.rows
#print axioms S5.cols
#print axioms S5.signR
#print axioms S5.gpos
#print axioms S5.sgcase
#print axioms S5.absrk
#print axioms S5.T
#print axioms S5.sumrk
#print axioms S5.sumgj
#print axioms S5.inv
#print axioms S5.shifted
#print axioms S5.price
#print axioms S5.shiftInv
#print axioms S5.priceInv
#print axioms S5.activeCases
#print axioms S5.step
#print axioms S5.priceUnit
#print axioms S5.radial
#print axioms S5.minimum
#print axioms S5.synth
#print axioms S5.reg
#print axioms S5.Ezero
#print axioms S5.regSynth
#print axioms S5.invSub
#print axioms S5.Emul
#print axioms S5.Eneg
#print axioms S5.kernel
#print axioms S5.invSynth
#print axioms S5.synthInv
#print axioms S5.svalSynth
#print axioms S5.obs
#print axioms S5.priceOf
#print axioms S5.feasible
#print axioms S5.registered
#print axioms S5.coefDistance
#print axioms S5.gridOK
#print axioms S5.witness
#print axioms S5.witness_ok
#print axioms S5.answer
#print axioms S5.min_coef
#print axioms S5.diff
#print axioms S5.flip
#print axioms S5.amp
#print axioms S5.diff_entry
#print axioms S5.ampNorm
#print axioms S5.flip_inj
#print axioms S5.gram
#print axioms S5.gram_entry
#print axioms S5.trDistance
#print axioms S5.trCoef
#print axioms S5.fixedState
#print axioms S5.diff_physical
#print axioms S5.tr_min
#print axioms S5.everyMask
#print axioms S5.Km
#print axioms S5.countCases
#print axioms S5.valueKm
#print axioms S5.signs
#print axioms S5.signedAnswer
#print axioms S5.physical_exact
#print axioms S5.registered_unit
#print axioms S5.registered_frames
#print axioms S5.true_device_entries
#print axioms S5.spectral_values
#print axioms S5.exact_semantics
#print axioms S5.witness_readout
#print axioms S5.complsign
#print axioms S5.cmpNonpos
#print axioms S5.phaseStep
#print axioms S5.phaseUnit
#print axioms S5.radial2
#print axioms S5.weighted
#print axioms S5.phaseLow
#print axioms S5.phaseObs
#print axioms S5.semantics
#print axioms S5.phase_unit_obs
#print axioms S5.phaseOK
#print axioms S5.phaseWitness
#print axioms S5.cost_exp
#print axioms S5.cost_spect
#print axioms S5.weak_min
#print axioms S5.weak_signed
#print axioms S5.stride
#print axioms S5.ist
#print axioms S5.aff
#print axioms S5.unAff
#print axioms S5.affOK
#print axioms S5.aE
#print axioms S5.kE
#print axioms S5.pol
#print axioms S5.mass
#print axioms S5.affPrice
#print axioms S5.p
#print axioms S5.h
#print axioms S5.L
#print axioms S5.M
#print axioms S5.pairs
#print axioms S5.pairL
#print axioms S5.affineShift
#print axioms S5.sum5
#print axioms S5.powDiag
#print axioms S5.pols
#print axioms S5.reflected
#print axioms S5.vn
#print axioms S5.vn3
#print axioms S5.J
#print axioms S5.xvar
#print axioms S5.tvar
#print axioms S5.yvar
#print axioms S5.vars_ge
#print axioms S5.pairStep
#print axioms S5.pairLower
#print axioms S5.bright
#print axioms S5.brightGe
#print axioms S5.brpol
#print axioms S5.brprice
#print axioms S5.pBoundWitness
#print axioms S5.brightPSD
#print axioms S5.sig
#print axioms S5.sig_mono
#print axioms S5.sig_odd
#print axioms S5.sig_pos
#print axioms S5.sig_cont
#print axioms S5.B0
#print axioms S5.B1
#print axioms S5.B2
#print axioms S5.station
#print axioms S5.pBound
#print axioms S5.p_pos
#print axioms S5.h_pos
#print axioms S5.station_cont
#print axioms S5.Bbound
#print axioms S5.station_mono
#print axioms S5.station_exists
#print axioms S5.beta
#print axioms S5.perp
#print axioms S5.vnre
#print axioms S5.vnim
#print axioms S5.Lne
#print axioms S5.vnpos
#print axioms S5.scaleNorm
#print axioms S5.bpos
#print axioms S5.bneg
#print axioms S5.betaL
#print axioms S5.betaSum
#print axioms S5.betaMu
#print axioms S5.support
#print axioms S5.strictX
#print axioms S5.tau
#print axioms S5.tauSum
#print axioms S5.kktMargin
#print axioms S5.scalarStrict
#print axioms S5.Min3
#print axioms S5.kkt
#print axioms S5.Jend
#print axioms S5.Jend_lower
#print axioms S5.Jend_at
#print axioms S5.endpoint_const
#print axioms S5.endpointMin
#print axioms S5.hd_of_im
#print axioms S5.theta_interior
#print axioms S5.radius_unique
#print axioms S5.fee
#print axioms S5.inRay
#print axioms S5.rayOK
#print axioms S5.midCoef
#print axioms S5.ray_eq
#print axioms S5.mid_ok
#print axioms S5.mid_fee
#print axioms S5.band_low
#print axioms S5.band_min
#print axioms S5.exactOK
#print axioms S5.exact_one
#print axioms S5.weak_one
#print axioms S5.zero_one
#print axioms S5.Band
#print axioms S5.insertBand
#print axioms S5.insert_psd
#print axioms S5.insert_cost
#print axioms S5.insert_min
#print axioms S5.midpoint
#print axioms S5.Jconj
#print axioms S5.minConj
#print axioms S5.signedGen
#print axioms S5.sign_id
#print axioms S5.full_pair
#print axioms S5.unit_price
#print axioms S5.strict_gain
#print axioms S5.phase_interior
#print axioms S5.physical_pair_interior
#print axioms S5.both_endpoints
#print axioms S5.full_unique
#print axioms S5.interior_one_physical
#print axioms S5.endpoint_one_physical
#print axioms S5.zero_four
#print axioms S5.mask_card
#print axioms S5.Jexplicit
#print axioms S5.forty
#print axioms S5.block_char
#print axioms S5.block_roots
#print axioms S5.inv5
#print axioms S5.amap
#print axioms S5.back
#print axioms S5.affinCert
#print axioms S5.affE
#print axioms S5.affineDFT
#print axioms S5.betaExplicit
#print axioms S5.eqStation
#print axioms S5.phase_chord
#print axioms CalShear.ref_window
#print axioms CalShear.active_window
#print axioms CalShear.whole_spectrum
#print axioms CalShear.base40
#print axioms CalShear.diag40
#print axioms CalShear.read40
#print axioms CalShear.C40
#print axioms CalShear.whole_hrow
#print axioms CalShear.whole_diag_truth
#print axioms CalShear.C40_bound
#print axioms CalShear.sourceOK
#print axioms CalShear.zband
#print axioms CalShear.dcExact
#print axioms CalShear.Author40
#print axioms CalShear.CanAuthor40
#print axioms CalShear.author_to_dense
#print axioms CalShear.source_cfun
#print axioms CalShear.section40
#print axioms CalShear.section40_dc
#print axioms CalShear.section40_world
#print axioms CalShear.forty_exact_iff
#print axioms CalShear.author_exact_iff
#print axioms CalShear.radius
#print axioms CalShear.threshold_lt
#print axioms CalShear.actual_small_risk
#print axioms CalShear.actual_B_threshold
#print axioms CalShear.true_unwrapped_alias
#print axioms CalShear.registered
#print axioms CalShear.registered_bound
#print axioms CalShear.cfun_registered
#print axioms CalShear.Reg40
#print axioms CalShear.CanReg40
#print axioms CalShear.registered_prior
#print axioms CalShear.section40_registered
#print axioms CalShear.registered_exact_iff
#print axioms Sparse.interp3
#print axioms Sparse.mask
#print axioms Sparse.phaseSum
#print axioms Sparse.freqW
#print axioms Sparse.weighted_lift
#print axioms Sparse.fine_refine
#print axioms Sparse.Locks
#print axioms Sparse.Locked
#print axioms Sparse.World
#print axioms Sparse.Ach
#print axioms Sparse.shift
#print axioms Sparse.shifted_truth
#print axioms Sparse.cfun_pi
#print axioms Sparse.plus
#print axioms Sparse.angY
#print axioms Sparse.genpos
#print axioms Sparse.lock_phase
#print axioms Sparse.sparse_section
#print axioms Sparse.three_exact
#print axioms Sparse.fine_lift
#print axioms Sparse.registered_in
#print axioms Sparse.four_exact
#print axioms Sparse.one
#print axioms Sparse.three_risk
#print axioms Sparse.minimum_frames
#print axioms Sparse.midY
#print axioms Sparse.midDC
#print axioms Sparse.physical_primal
#print axioms Sparse.primal_lower
#print axioms Sparse.Cert
#print axioms Sparse.cert
#print axioms Sparse.spike
#print axioms Sparse.cert_feasible
#print axioms Sparse.missing_four_lower
#print axioms Sparse.angR
#print axioms Sparse.joint_read
#print axioms Sparse.vv
#print axioms Sparse.Dual
#print axioms Sparse.dual
#print axioms Sparse.slope
#print axioms Sparse.dot5
#print axioms Sparse.l1
#print axioms Sparse.total
#print axioms Sparse.dual_bound
#print axioms Sparse.dual_ann
#print axioms Sparse.dot5_bound
#print axioms Sparse.erase_source
#print axioms Sparse.alias_refine
#print axioms Sparse.lift_row
#print axioms Sparse.measure_stencil
#print axioms Sparse.joint_quotient
#print axioms Sparse.missing_four_exact
#print axioms Sparse.maskRisk
#print axioms Sparse.full_mask_table
