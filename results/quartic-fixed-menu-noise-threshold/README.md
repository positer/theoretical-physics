# A fixed-menu noise threshold for bounded quartic observations

Project technical note, version 1.1 (revision of v1.0; same result partition). Shi Pu (蒲实), project maintainer and editor.

## Result

For real two-atom laws on [-1,1] with mean zero and second moment 1/4, estimate E[1/(2−X)] through expectations of real polynomials of degree at most four, bounded by one on the entire interval. Each observation has a freely chosen deterministic error in the closed interval [-ε,ε]; menu fixed before observation, decoder arbitrary.

Version 1.0 established a precise noise threshold εc≈0.667417082034169: for 0<ε<εc two fixed probes strictly improve on the best single probe; for ε=0 or ε≥εc one probe attains the worst-case minimax error of all probes. At ε≥3/4 the constant midrange decoder already suffices. All these claims are retained.

**New in version 1.1.** Set v∈[11/50,6/25], W=v+v³, D=3/2−W, s=14D/(9+8D) and E(v)=(3−2v−2v³)/[4(1−v²)²(1+v²)]. The explicit legal probes T₃ and Z_v attain the all-probe minimax radius s/63 for ε=E(v), and the same value is optimal among all fixed two-probe menus. E is continuous strictly decreasing, with unique inverse over this interval, whose noise endpoints are approximately 0.663372387451989 and 0.668522759172415. With ε*=E(6/25), this proves exactly two probes are necessary and sufficient for equality to the all-probe radius throughout [ε*,εc). Two suffice for every ε≥ε*; at εc and above one suffices. The pair may depend on the known noise. The lower endpoint ε* is sufficient, not asserted sharp globally; for 0<ε<ε* we do not provide the exact two-probe value or guarantee attainability of all-probe precision.

- [Manuscript](manuscript/note.pdf) · [TeX](manuscript/note.tex).
- [Proof map and reproducibility](verification/README.md) · [Lean sources](lean/) · [Checksums](verification/SHA256SUMS).
- [Rights and attribution](NOTICE.md).
- Current scientific v1.1 release, canonical archive packaging v1.1.1: [DOI 10.5281/zenodo.25831318](https://doi.org/10.5281/zenodo.25831318) · [fixed Git source tree](https://github.com/positer/theoretical-physics/tree/47ed76d5816dda6e0ec426eed0b7347d92984c61/results/quartic-fixed-menu-noise-threshold) · [all versions DOI 10.5281/zenodo.25824766](https://doi.org/10.5281/zenodo.25824766). Historical v1.1 DOI 10.5281/zenodo.25831251 has CRLF archive conversion; v1.1.1 corrects only source packaging, not the manuscript or results.
- Previous v1.0 record: [DOI 10.5281/zenodo.25824767](https://doi.org/10.5281/zenodo.25824767), [fixed Git source tree](https://github.com/positer/theoretical-physics/tree/9326f3168ec15346ba182fb98f5bb78b75c7497f/results/quartic-fixed-menu-noise-threshold).
- Underlying earlier single-read note: [DOI 10.5281/zenodo.25751163](https://doi.org/10.5281/zenodo.25751163).

We claim neither the classical support extremal nor the predecessor single-observation curve as novel. No claim about stochastic observations, adaptation, arbitrary other physical models, or human peer review.

**Contributions.** 蒲实（项目维护者／编辑）提供技术整合方向。AI 参与并完善命题构造，补全数学证明与整合推导，构建 Lean 4 形式化，并参与独立复核。Independent AI review and Lean kernel verification are not human peer review or journal acceptance.
