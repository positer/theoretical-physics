# Statement coverage: preparation costs of prescribed phase changes

Model: one fixed static positive semidefinite trace-one state on forty labels (twenty disjoint two-state blocks). In each of four spatial-angular bands k runs over five Fourier coefficients. The reference coefficient is 1 at k=0 and 0 otherwise. All admitted coefficients obey |c_k|≤1. Each of five frames has the same fixed source and brightness at least 1. The prescribed phase changes by +θ or −θ on the indicated mask. On its complement the registered intrinsic spectrum is either exactly the complex number 1, or lies on the positive real ray at radius at least 1. These are different optimization problems.

| Manuscript statement | Concrete declarations (namespace S5 unless stated) |
|---|---|
| All five-frame masks and their cardinality; no assumption of a special representative | everyMask, mask_card, countCases, midpoint, affinCert, affineDFT |
| Actual fixed source and trace metric; not a free coefficient surrogate | CalShear.blockState, diff_physical, true_device_entries, gram_entry, spectral_values, trCoef, forty, block_char, block_roots |
| DFT pair/inversion, actual inherited frame values and known-gain readout compatibility | synthInv, invSynth, svalSynth, witness_readout, CalShear.general_spectrum |
| Complex registration all masks, exact K entries and candidate attains | minimum, priceUnit, feasible, witness_ok, exact_one, valueKm, physical_exact |
| Phase-only except size two, and zero angle including size two | phaseLow, phaseWitness, weak_one, weak_signed, zero_one, zero_four |
| Exceptional two-frame convex lower, feasible true optimizer | pairLower, brprice, brightPSD, mid_ok, band_low, band_min |
| Interior: unique stationary scalar x in (0,p(1−cos θ)), global box certificate, strict decrease, exact scalar minimum | station_exists, kkt, theta_interior, strict_gain, Jexplicit, betaExplicit, eqStation, interior_one_physical, physical_pair_interior |
| Opposite phases: unique x=2p, one-band unscaled cost 1+3/√5, strict decrease from exact complex registration | Jend_lower, Jend_at, endpoint_const, endpointMin, endpoint_one_physical, both_endpoints |
| Actual nonsymmetric adjustments unique, not just the reflection averages | radius_unique, band_low, full_unique, midpoint; for signed bands use sign_id, minConj; for endpoints use endpointMin |
| One selected band /40, four signed bands /10 | insert_psd, insert_cost, insert_min, physical_exact, weak_signed, full_pair, physical_pair_interior, both_endpoints |
| Phase chord equals 2 abs(sin(θ/2)) | phase_chord |

In Lean, J is five times the unnormalized *one-band coefficient cost* at the reflection-symmetric profile: J/5 = Σ_k |c_k−δ_{k0}|. A single changed band contributes (J/5)/40 to the actual trace distance; four signed bands contribute (J/5)/10. p=(√5−1)/2 and h=1+p. The positive optimal brightness increment is only at the affine midpoint (the other four brightnesses equal 1). The scalar rigidity theorem assumes a nonzero angle; no uniqueness of a below-floor or unrestricted brightness model is claimed.

Kernel proof route: finite integer/radical certificates for all 32 masks are evaluated using ordinary kernel-checked decision procedures, not external trusted numerical certificates. The pair proof derives a Fourier lower bound for any admissible, potentially nonsymmetric five-vector. It exhibits the legal midpoint source by inverse DFT including the per-coefficient positivity bounds. Interior optimality uses a global supporting inequality plus strictness, with a separate real support certificate for ±π. These support inequalities avoid requiring that each displayed derivative in the manuscript be separately formalized. Equality forces nonnegative pairs of excess radii individually to be zero and the remaining coordinate to be the stated unique scalar.

The scope is the attained optimal preparation cost in the stated source class. No theorem about optimized marked-shear estimation risk over a trace-radius ball, continuous Penrose geometry, laboratory realization, noise distribution, or general novelty is certified by this package.
