# Five exact, fixed-menu noise points for the two-atom bounded-quartic model

**Private, source-only formal checkpoint (2027-01-01).** No journal submission, DOI, peer review, or priority assertion accompanies this archive. The primary statement is `QStrip.Universal.complete_five` in `lean/AllFive.lean`. Programmatic and Lean proofs complement, not replace, an independent assessment of the theorem's meaning.

## The statement actually checked

For two probability atoms in [-1,1] with zero first moment and second moment 1/4, the target is the mean of 1/(2−x). Each prechosen read is the expectation of one real polynomial of degree ≤4 with absolute value ≤1 **at every point in [-1,1]**. Every coordinate read may have any error in the closed interval [-ε,ε]; this is not a stochastic/dithering model. A single arbitrary function of the noisy **full data vector** must attain the requested worst-case absolute error, simultaneously for all allowed priors and data.

Put T(v)=(v+v³)/2, D(v)=1/[(1−v²)(1−v⁴)], a=3/4, b=15/8, ε(v)=(a−T(v))D(v), r(v)=(a−T(v))/{16[(b−T(v))²−(a−T(v))²]}. The decimals in this table are **exact rationals**, not approximations.

| v | Minimum number of prechosen reads needed to attain r(v) at ε(v) |
| --- | ---: |
| 0.2501 | 2 |
| 0.2544 | 4 |
| 0.25447121 | 8 |
| 0.254471211239 | 10 |
| 0.25447121123985764803 | 18 |

For each row the kernel checks three statements: (1) there exists a legal menu of that length and a decoder attaining the radius; (2) every legal finite menu attaining it has at least that many reads; (3) **no legal finite menu of any size** can attain a strictly smaller radius. The third statement also has the common-pair operational witness independent of the menu. The companion theorem `QStrip.Universal.lower_any_index` proves the same bound for every index type (even noncompact or uncountable), and `QStrip.Universal.complete_five` proves that each of the five radii is exactly the minimax radius of the full family of all legal quartic probes. We do not transfer this conclusion to adaptive reads or stochastic noise.

## What does the work

* `TrueSupport` uses the preceding public Zolotarev support certificate; reflection and sign changes transfer it to both signs, including 0. The claimed bound is for the actual supremum over all legal polynomials. A global, strictly monotone coordinate change differentiates it with respect to the physical midpoint on |u|<2/5. Existence on the closed boundary |u|=2/5 does not assert differentiability there.
* `GateGeometry` proves the exact comparison between the true positive gate and a rational quadratic sign test, and proves its convexity on the positive physical domain by supporting it by positive combinations of 1/y and 1/y². `GateDecision` transports to and from the original public two-atom, arbitrary-decoder criterion. It also supplies the common-endpoint chord proving that no lower radius is possible.
* `FiniteCertificate` constructs each actual read from the two-sided support. At successive endpoints each signed true read exceeds the gate; the gate's secant bound covers the complete continuum between them. For necessity, a finite set of **strictly interior** contact tests forces distinct physical reads: sign continuity prevents a single read using opposite signs, and true support upper bounds an affine interpolant at each interior witness. Injection into the legal menu counts actual reads, not signed readouts.
* `RationalVerifier` proves soundness of the rational dataset checks. There are 42 upper segments (84 checked segment endpoints), 42 packing points, and 233 unordered-pair exclusions. The lower amplitude at each packing point only has to satisfy its rational gate inequality. It is not necessary to trust a producer's approximate square roots. All five case modules use **`decide +kernel`**, not `native_decide`, not a call out to Python, and no axioms of correctness for the input tables. Python is used only to render the case files and separately replay the rational certificates.
* Separate auxiliary checkpoints, not premises of the five-point theorem: `Critical` proves a unique simple contact-polynomial root on [0,.26] and brackets it strictly between 25447121123985764803/10²⁰ and 25447121123985764804/10²⁰; `VariableChain` proves the curved harmonic two-point inequality and the uniform logarithmic remainder **for a chain satisfying the documented one-step hypotheses**. Neither those bridges nor the five finite points establish the continuous unknown optimal step-count function, the general optimality of the greedy recurrence, or a full asymptotic/O(1) theorem in the physical model. No uniqueness of optimal menus is asserted.

## Reproduction

Use an already installed fixed Linux Lean 4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, and its compiled import closure. Set FIXED_ENV to the directory containing the lean-4.36.0-linux and mathlib4 subdirectories. Then run:

    sha256sum -c SHA256SUMS
    FIXED_ENV="$FIXED_ENV" JOBS=3 python3 REPLAY.py

The replay regenerates the five input modules, compares every source byte to the frozen files, recompiles **all included Lean units from source in a fresh temporary directory** and checks the axiom list of every named new public declaration. No compiled project modules, third-party binary, papers, keys or user computer files are included. `receipts/source-provenance.tsv` gives fixed Git blob IDs or preceding private-package references for inherited modules. `receipts/clean-replay.txt` is the actual replay log. The external Lean/mathlib cache is not a project proof oracle; the public dependencies are pinned. The source data can be inspected at `data/interior.json`; the corresponding generator for the Lean representation runs from a temporary working directory with a 'build' subfolder. The independent human review status is unchanged (none claimed). See `PRIOR_NOTICE.md` for inherited rights and attribution.
