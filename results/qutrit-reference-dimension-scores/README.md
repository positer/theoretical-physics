# Three exact reference-dimension scores for a finite qutrit channel

Project technical note, v1.2 addendum (2 January 2027). The concept DOI is [10.5281/zenodo.25865822](https://doi.org/10.5281/zenodo.25865822). Earlier versions are retained. Pu Shi is the project maintainer and editor.

## v1.2: all-angle coherent target and reference dimension

Public archival DOI: [10.5281/zenodo.25897304](https://doi.org/10.5281/zenodo.25897304). [Fixed source](https://github.com/positer/theoretical-physics/tree/52757b91dfe9e44a892ef46e1b666511b51251c6/results/qutrit-reference-dimension-scores) is the archive-matched version. Both public files were re-downloaded and their SHA256 hashes matched the local fixed artifacts.

For p=1 and arbitrary real R, write θ=2π/3−R and c=cos θ. The exact full-reference contrast is e3=(1+√(4−3[max(c,0)]²))/3. A two-dimensional reference attains that value iff c≥0 or c=−1. A single reference level has e1≤5/6, with equality iff c=0 or c=−1. The full-circle blind plateau is e1=2/3 iff c≥√(7/12); for c≥0, b=2√(4−3c²)/3 gives e1=max(2/3,1/6+b/2) and e2=e3=1/3+b/2. The true finite 21-setting instrument, normalized finite mixed preparations, common contraction detector, attained maxima and strict two-reference gaps are all included. This is not a general quantum-information theorem, laboratory test or unknown-angle estimation result. No new general mixed-target claim is included in v1.2.

- [Cumulative ten-page PDF](manuscript/qutrit-reference-v1.2.pdf)
- [Coherent-angle addendum](manuscript/coherent-angle.pdf) and [exact TeX](manuscript/coherent-angle.tex)
- [Lean scope and replay](lean/COHERENT-CORE.md), [source manifest](lean/SHA256SUMS-coherent), [cloud proof log](lean/fresh-coherent.log)
- [Independent publication gate](verification/SCOPE-coherent.md), [fresh reviewer log](verification/coherent-independent-replay.log), [complete gate archive](verification/independent-coherent-gate.zip)

47/47 compilation units independently passed in fixed Lean 4.36.0 and Mathlib fc4f59e, 345 named declarations and 238 public theorems (121/98 new). All 612 project-owned imported constants use only the three standard axioms. All 48 prior source archive members are byte identical. Independent reviewer verified three additional strict physical statements. Warning-line counts v1.0 35, v1.1 0, v1.2 41 (76 total); the helper legacy grouping is not a per-version count. The exact addendum PDF and TeX were independently visually checked. This is AI-assisted technical-note verification, not human peer review or priority certification. The previous record archive DOI is [10.5281/zenodo.25892330](https://doi.org/10.5281/zenodo.25892330).

## v1.1: exact positive-resonance scores

Public archival DOI: [10.5281/zenodo.25892330](https://doi.org/10.5281/zenodo.25892330). The [fixed source](https://github.com/positer/theoretical-physics/tree/39fcc208d744ed383ad9c3ca287dc0d043cadecf/results/qutrit-reference-dimension-scores) is the archive-matched version. The concept DOI is [10.5281/zenodo.25865822](https://doi.org/10.5281/zenodo.25865822). The two public files were downloaded again and their SHA256 matched the archived files.

At R=+2π/3, mix identity with the diagonal unitary branch at weight p. If τ=1/3−p≥0 and c=√(4/9+2τ+3τ²), the attained signed contrasts are e1=max(2/3,1/6+c/2,4/9+τ), e2=max(1/3+c/2,11/18+τ), e3=1−p. The hierarchy is strict for 0≤p<1/3; for 1/3≤p≤1 all equal 2/3. Exact support transitions are (2√6−3)/9 and (2√3−1)/9; both ties are included. The same actual 21-setting instrument, finite normalized ensembles and a common arbitrary contraction detector are used. This is a specific known-channel benchmark, not a claim about general Nielsen complexity, arbitrary angles, or laboratory performance.

- [Cumulative manuscript (v1.0 plus v1.1 addendum)](manuscript/qutrit-reference-v1.1.pdf)
- [Resonance addendum PDF](manuscript/qutrit-resonance.pdf) and [TeX](manuscript/qutrit-resonance.tex)
- [Resonance source map and replay](lean/RESONANCE.md)
- [Independent scope and audit](verification/SCOPE-resonance.md), [fresh log](verification/independent-resonance-fresh.log) and [declaration audit](verification/independent-resonance-audit.txt)

The cumulative Lean closure independently compiled 32/32, 224 declarations / 140 public theorems, 76 new declarations / 51 new theorems. No new warnings or axioms; old source byte-for-byte retained. The new corpus does not claim historical priority or external peer review.

## v1.0: identity target (retained)

For the fixed seven-Kraus channel versus identity, the greatest signed one-outcome Born-probability contrasts for reference dimensions 1, 2, 3 are respectively 7/9, 17/18, 1. The result covers finite ensembles of normalized coefficient matrices and a common arbitrary finite contraction detector. The same scores hold for the constructed 21-setting averaged qutrit Fourier device with a maximally mixed spectator qubit bath and with the setting label discarded.

- [Manuscript](manuscript/qutrit-filter.pdf) and [TeX](manuscript/qutrit-filter.tex).
- [Formal scope map](verification/SCOPE.md).
- [Verified Lean source and reproducibility instructions](lean/README.md).
- [Independent clean source gate](verification/independent-source-gate.txt).

All 15 compilation units (14 mathematics plus audit) passed a separate fresh Lean 4.36.0 replay; 148 declared names including 89 public theorems use only the three standard foundations. See the exact lock and both log files. Some linter warnings are nonblocking.

The main exact statements are `NTag.Qutrit.arbitrary_filter_maxima` and `NTag.Qutrit.raw_all_measurements`. The usual effect/spectral/Helstrom interpretation is mathematical context, not a separately formalized general trace-norm API. No claims about other reference sizes, maximizing-input classification, nonzero evolution angles, unaveraged protocols or laboratory performance are included. Full-reference perfect discrimination is established by Sacchi; known general and exact different-model hierarchies are cited. This is a narrowly scoped explicit benchmark, not a historical priority or journal-level novelty claim.

Pu, Shi is the project maintainer/editor. Independent checking means a separate AI-agent review and fresh Lean replay, not human peer review. No additional reuse license is granted. See [provenance](notices/NOTICE.md).