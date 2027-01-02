# M-ARCH-05: a finite Wilson-line readout theorem

The executable proof concerns the explicit flat SU(5) Wilson matrices on the lens-space
model Q=L(15,1) from Friedmann and Witten, arXiv:hep-th/0211269v3, §3.
The paper supplies the physical/geometric origin of the threshold expression. This
formalization starts with the actual matrices and that expression. It is not a
formalization of analytic torsion, the full spectrum of a continuum Laplace operator,
the construction of a compact G2 manifold, or a claim about any realized detector.

All phases, amplitudes, linear maps and Born probabilities below live over mathlib's ℂ.
All maximizations are operational (no hypothesis-dependent access to the readout).
Only nonnegative coherently calibrated winding on a single loop is counted:
the maximum winding label, not total time, arbitrary circuit-query cost or measurement count.

## Reproducibility

Lean 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9.
Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Use this mathlib
checkout's lake-manifest.json for transitive dependencies; hydrate its official mathlib cache.
Point LEAN_HOME to the corresponding Lean distribution and MATHLIB_SRC to the checkout.
Then invoke `bash replay.sh` from the source bundle. The script writes objects to
a fresh directory, refuses an existing set of .olean files and checks all explicitly
named definitions, structures and theorem axioms. It never needs a GPU, any simulation
data, the user's PC, a downloaded .olean from this project, or an external prover.

## Claim-to-code map

- `FW/Base.lean`: ζ=exp(2πi/15), actual matrix U, its winding powers,
  (U_8/U_5)'s common scalar, chord identity z_chord, ten allowed residues and threshold=45.
- `FW/Holonomy,Fibers,Geometry,Core`: exact Wilson orders, SU(5) norm/determinant,
  true full matrix conjugations coincide exactly at equal mod-3 residue; five
  possibilities in every fiber; matrix_central and same_center_lifts exhibit the
  central fifth roots. negative_doublet justifies the +12 implementation of −3.
  rank_fixed computes the true complex finrank of the fixed-vector subspace.
  Identification with parallel fundamental sections of the flat bundle uses the
  standard holonomy–parallel-section theorem externally, not a Lean topology claim.
- `FW/Detector,Optimal,Core`: for arbitrary winding k, arbitrary finite untouched
  reference and common linear contraction (the accepted Kraus outputs stacked),
  maximal signed single-outcome Born contrast equals |sin(2πk/5)|.
  Physical upper, explicit normalized doublet-coordinate witness and one common
  legal measurement, finite mixture upper and the exact direct-sum overlap.
- `FW/Paths,TwoBudget,Restricted`: fixed neutral doublet uses both eigencoordinates
  with compensating duals. The path-only rank-one common readout distinguishes them
  perfectly on winds 0,1,2 with weights p,q,p; any maximal winding ≤1 on the
  full finite system has contrast bounded by sin(2π/5)<1 (duplicated path or
  finite-reference labels allowed). p=(5−√5)/10 and q=√5/5.
- `FW/Uniform,Endpoints`: readout after uniformly unobserved internal color: exact
  two-arm value |3*u(k)+2|/5 times |sin(2πk/5)| (u(k)=ζ^(10k)). At k=1 the
  prefactor is √7/5; at k=3 the contrast is sin(π/5). upper and attainment both
  apply with common path detector. uniform_mixed in Core handles finite mixtures.
- `FW/Singlet,Effects,Blind`: explicit normalized F⊗F* wave δij/√5; K acts only on
  path/reference. Summing all color/dual output energies reproduces the full five-state
  trace and weights 3/5,2/5. An extremal common contraction forces orthogonality
  of all positive input/output cross-branches; hence actual perfect readout forces
  the three moment zeros. No root-vanishing or spectral-optimality axiom.
- `FW/Nine,DFT,Resource,Restricted`: on winding labels ≤8 the three zero moments
  contradict nonnegative normalization. The finite Fourier decomposition uses
  residues modulo 3, then Re η>0 with η=ζ³. Arbitrary finite winding/refinement
  labels push forward to a nine-bin distribution. No bounded-winding mixture can
  be perfect. Winding 0,3,9 with weights p,p,q gives perfect contrast for the
  uniformly traced sector with one real rank-one readout. min_budget is a single
  IsLeast theorem over finite path and output dimensions. No winding≤8 optimum
  value, uniform numeric gap, implementation of a gravitational/cosmological probe,
  or detectability of this signal in a real experiment is claimed.

The manuscript may cite elementary facts outside this source (in particular the
positive square root of a finite positive effect representing it by a Kraus
contraction, and the interpretation of a holonomy representation as a flat bundle).
Those facts are not new results proved in this bundle. The entire proof here uses only
finite-dimensional quantum kinematics and the exact source model. This is not the
complete M-theory architecture or a matched cosmological observation.

## Frozen evidence

The source directory contains no project .olean files. The recorded fresh replay promotes
all Lean warnings to errors and audits 182 explicitly named declarations (125 theorems
and 57 definitions/structures) across 18 math modules, plus a nineteenth audit module.
Two standard decidability instances are used to reduce finite sets. Every explicit
theorem/definition appears with its source location in evidence/declarations.tsv and
has a kernel axiom result in evidence/axioms.log. The reproducible object manifest
in evidence/object-sha256.txt identifies this compilation's outputs; a different
host/toolchain installation path can affect object hashes even for equivalent proofs.
SHA256SUMS lists the delivered source, lock record and evidence, excluding itself.
