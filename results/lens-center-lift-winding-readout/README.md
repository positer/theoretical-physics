# Reading a center-lift ambiguity in a local G₂ gauge sector

Project technical note v1.0, 2 January 2027. Public archival DOI [10.5281/zenodo.25893441](https://doi.org/10.5281/zenodo.25893441); [fixed source](https://github.com/positer/theoretical-physics/tree/e559f7ca1b050743c1fe1c5b40cf03288cc9a569/results/lens-center-lift-winding-readout). Both public files were re-downloaded and their SHA256 verified against the fixed archive.

A concrete pair of SU(5) Wilson holonomies on the marked lens space L(15;1) in the published Friedmann–Witten local gauge-sector calculation has identical adjoint conjugation and identical one-loop gauge threshold L=45; its fundamental lifts have orders 3 and 15. Ordinary uncontrolled quantum conjugation channels are identical too. In a specified calibrated coherent-path experiment, arbitrary joint access or a selectable neutral doublet permits perfect discrimination with maximum nonnegative winding 2. With a fixed uniform neutral fundamental-antifundamental probe, both colors discarded and only path readout, the exact minimum increases to 9, with a three-arm witness at 0, 3, 9. The lower bound includes all finite independent path references and finite mixed preparations, without target access.

- [Manuscript PDF](manuscript/lens-readout.pdf) and [TeX](manuscript/lens-readout.tex).
- [Exact Lean source and claim map](lean/README.md).
- [Independent verification scope](verification/SCOPE.md), [fresh replay](verification/independent-replay.log), [axioms](verification/independent-axioms.log).
- [Contribution and rights](notices/NOTICE.md).

19/19 cloud Lean 4.36.0 compile units, 182 named declarations including 125 theorems, all independently replayed with warning-as-error and standard three axioms only. Object hashes, canonical logs and axiom audit match byte-for-byte. The formalization uses the exact supplied analytic threshold expression, Wilson matrices and actual finite Born models. The known geometric/analytic torsion inputs, generic density/effect equivalences, global compactification and experimental accessibility are not new formalized results. This is a conditional local gauge-sector/resource distinction, not a derivation of a full M theory, general quantum channel discrimination novelty, observable data fit, or independent human peer review.
