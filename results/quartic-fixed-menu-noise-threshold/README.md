# A fixed-menu noise threshold for bounded quartic observations

Project technical note, version 1.5 (same result partition as v1.0 through v1.4). Shi Pu (蒲实), project maintainer and editor.

## Result

For real two-atom laws on [-1,1] with mean zero and second moment 1/4, estimate E[1/(2−X)] through expectations of real polynomials of degree at most four, bounded by one on the entire interval. Each observation has a freely chosen deterministic error in the closed interval [-ε,ε]; menu fixed before observation, decoder arbitrary.

Version 1.0 established a precise noise threshold εc≈0.667417082034169: for 0<ε<εc two fixed probes strictly improve on the best single probe; for ε=0 or ε≥εc one probe attains the worst-case minimax error of all probes. At ε≥3/4 the constant midrange decoder already suffices. All these claims are retained.

**New in version 1.1.** Set v∈[11/50,6/25], W=v+v³, D=3/2−W, s=14D/(9+8D) and E(v)=(3−2v−2v³)/[4(1−v²)²(1+v²)]. The explicit legal probes T₃ and Z_v attain the all-probe minimax radius s/63 for ε=E(v), and the same value is optimal among all fixed two-probe menus. E is continuous strictly decreasing, with unique inverse over this interval, whose noise endpoints are approximately 0.663372387451989 and 0.668522759172415. With ε*=E(6/25), this proves exactly two probes are necessary and sufficient for equality to the all-probe radius throughout [ε*,εc). Two suffice for every ε≥ε*; at εc and above one suffices. The pair may depend on the known noise. The lower endpoint ε* is sufficient, not asserted sharp globally; for 0<ε<ε* that window does not provide the exact two-probe value or guarantee attainability of all-probe precision.

**New in version 1.2.** With v=253/1000, fix ε₀=87914694500000000/133165157503793247 (about 0.6601929224). The three individually bounded, preselected quartics Z(4/25), Z(6/25) and Z(253/1000) attain the all-probe worst-case error r₀=1230805723/84809006028. Every particular preselected menu with at most two probes has error strictly larger than r₀. Thus the minimum number that can **attain** all-probe precision is exactly three at this noise level. Version 1.2 alone did not assert a uniform positive gap over all two-read menus, a three-read noise interval, or a globally sharp transition. The bounds apply to deterministic closed error intervals and arbitrary decoders, not to finite-sample experimental statistics.

**New in version 1.3.** At each positive noise an optimal pair of genuine interval-bounded quartic probes exists. At ε₀, its error exceeds all-probe risk by a single strictly positive gap valid for every pair. That version did not determine its size or an optimizer's coefficients. For any fixed labeled menu, a pointwise probe change of at most δ changes risk at ε>0 by at most δ/[27(ε+δ)]; increasing noise from b to a (0≤b≤a, a>0) increases risk by at most (a−b)/(27a). No three-read optimality interval or adaptive prescription is asserted.

**New in version 1.4.** At the same rational noise epsilon0, the best fixed pair’s excess risk over the all-probe risk is strictly greater than 3.71954×10⁻⁹ and at most 3.71956×10⁻⁹. The two explicit actual quartics Z(22526652284555/10^14), Z(25262034058327/10^14) certify the upper endpoint and are within 2×10⁻¹⁴ of optimal risk, without identifying an exact optimizer. The bound is for a single noise point, not adaptive reads, stochastic noise or a three-read noise interval. The entire 53-unit source closure was replayed and 25 new declarations audited using only the three standard axioms.

- [v1.4 proof map](verification/v1.4-proof-map.md) · [formal checkpoint](verification/v1.4-formal-checkpoint.zip) · [rational certificate](verification/v1.4-certificate/certificate.py).

- [v1.3 proof and source trace](verification/v1.3-proof-map.md) · [self-contained replay bundle](verification/v1.3-formal-checkpoint.zip).
- Previous v1.4 archive: [DOI 10.5281/zenodo.25859856](https://doi.org/10.5281/zenodo.25859856), [all versions](https://doi.org/10.5281/zenodo.25824766), [fixed source](https://github.com/positer/theoretical-physics/tree/834af4ba2495b920205eec3cec840145444d4a27/results/quartic-fixed-menu-noise-threshold).
- Previous v1.3 archive: [DOI 10.5281/zenodo.25857824](https://doi.org/10.5281/zenodo.25857824), [all versions](https://doi.org/10.5281/zenodo.25824766), [fixed Git source](https://github.com/positer/theoretical-physics/tree/b0c565ac341971fa1dfdb0b934a7ba0affa3b8d8/results/quartic-fixed-menu-noise-threshold).
- Previous v1.2: [DOI 10.5281/zenodo.25837827](https://doi.org/10.5281/zenodo.25837827), [fixed predecessor](https://github.com/positer/theoretical-physics/tree/ddfc0407d01e72070eb51f9aa3c010288c28dbc2/results/quartic-fixed-menu-noise-threshold).
- [Current v1.5 manuscript](manuscript/note-v1.5.pdf) · [TeX](manuscript/note-v1.5.tex). [Preserved v1.4 PDF](manuscript/note.pdf) · [TeX](manuscript/note.tex).
- [Proof map and reproducibility](verification/README.md) · [Lean sources](lean/) · [Checksums](verification/SHA256SUMS).
- [Rights and attribution](NOTICE.md).
- Previous v1.1.1 archive: [DOI 10.5281/zenodo.25831318](https://doi.org/10.5281/zenodo.25831318), [fixed predecessor source](https://github.com/positer/theoretical-physics/tree/47ed76d5816dda6e0ec426eed0b7347d92984c61/results/quartic-fixed-menu-noise-threshold).
- Previous v1.0 record: [DOI 10.5281/zenodo.25824767](https://doi.org/10.5281/zenodo.25824767), [fixed Git source tree](https://github.com/positer/theoretical-physics/tree/9326f3168ec15346ba182fb98f5bb78b75c7497f/results/quartic-fixed-menu-noise-threshold).
- Underlying earlier single-read note: [DOI 10.5281/zenodo.25751163](https://doi.org/10.5281/zenodo.25751163).

We claim neither the classical support extremal nor the predecessor single-observation curve as novel. No claim about stochastic observations, adaptation, arbitrary other physical models, or human peer review.

**Contributions.** 蒲实（项目维护者／编辑）提供技术整合方向。AI 参与并完善命题构造，补全数学证明与整合推导，构建 Lean 4 形式化，并参与独立复核。Independent AI review and Lean kernel verification are not human peer review or journal acceptance.

- [Independent v1.3 mathematical and editorial review](verification/independent-v1.3/REVIEW.md). Both clean 50-unit replays completed and every module log matched; this is not human peer review.

Independent publication-level AI review: [review](verification/v1.4-independent-review.md) and [self-contained replay evidence](verification/v1.4-independent-publication-gate.zip). All 53 units independently replayed, every module log matched the originating package, and an additional theorem checked the original priors, observations and decoder quantifiers. Not human peer review.


## Version 1.5 (2 January 2027)

At the exact rational parameters v = 0.2501, 0.2544, 0.25447121, 0.254471211239, 0.25447121123985764803, respectively, the minimum cardinality attaining the all-probe minimax radius is **2, 4, 8, 10, 18**. Each shorter fixed physical menu, including the empty menu, has strictly larger minimax risk; this is not a uniform gap across menus, a complete transition diagram, a general greedy theorem, an asymptotic law, or an adaptive/statistical recovery result.

- [Actual Lean closure and exact rational data](lean/v1.5/README.md): independent source-only replay of 33 units (83 theorems among 153 audited named declarations), plus two independent audit modules (3 and 2 theorems); only Classical.choice, Quot.sound, propext. This is the new closure; the previous 53-unit closure remains preserved separately and was not freshly replayed for this version.
- [Proof correspondence and publication scope](verification/v1.5-proof-map.md).
- [Frozen source ZIP](verification/v1.5-formal-checkpoint.zip) · [independent replay ZIP](verification/v1.5-independent-publication-gate.zip) · [new-version checksums](verification/v1.5-SHA256SUMS).
- The inherited v1.4 results, scripts and reproducibility record remain at the previous fixed Git commit and DOI above. The source and evidence ZIPs retain their original checkpoint provenance; this does not denote a new license. Independent AI review and Lean kernel verification are not human peer review.
