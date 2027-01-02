# Verification scope

Source archive SHA-256: 50869ea7237642fa79ed2b37c0cbc6541e8e6a017e4bca11e8f84e7152fddc24.
Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9); Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The Mathlib dependency manifest is an unmodified upstream snapshot (SHA-256 11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5); see its upstream Apache-2.0 project and dependency metadata.

All theorem names are in namespace BandCal:
- Core: `tubes` handles unequal closed radii, `pair_sort` and `sum_bound` handle gain/assignment optimization.
- Model: `extrema`, `exact`, `exact_decoder` for the true all-angle cosine models, actual traces, arbitrary decoder and both sides of equality.
- Grid/Cross: `sinusoid`, `width_pair`, `grid_threshold`, `grid_decoder`, `cross_threshold`, `cross_decoder`. Independent phase/gain/baseline and swaps all quantified, row/column intersection entered once.
- Compact/Results: `compact_extrema`, `compact_width`, `compact_grid_decoder`, `compact_cross_decoder`; true nonempty compact phasor image, no continuous lift assumption.
- Regular/Parity/Results: `reduce_sample`, `width_even`, `width_odd`, `regular_threshold`, `regular_gamma_actual`, `full_width`, `full_gamma_actual`, `regular_cross_threshold`. Actual Fin N regular grid for all N≥2.
- Examples: `cross_count`, `example_grid`, `example_cross`, `gamma_two`, `axis_reflect`; Results `example_full`, `example_four`. All exact manuscript constants.
- Calibration: supplemental comparisons for fixed equal gain on continuum and fixed absolute error floor; not needed for main manuscript.
- Audit: direct #print axioms on every named project declaration, independent replay included separately.

No formal claim about underlying actual QWZ eigenvalue calculations, spectral saddle identities, field theory, hardware noise, or originality is made. See the manuscript for classical polygon-width and set-membership literature.
