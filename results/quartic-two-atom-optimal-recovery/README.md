# One bounded quartic observation on a two-atom moment fibre

Project technical note, version 1.0, 29 December 2026. Shi Pu (蒲实), project maintainer and editor. Independent result partition for `positer/theoretical-physics`.

## What the note establishes

The unknown law has at most two atoms on the real interval [-1,1], mass 1, mean 0 and second moment 1/4. Before a single observation one fixes a real q of degree at most four, bounded on the **entire interval** by 1 in absolute value. The actual observation is E[q(X)] plus an arbitrary error in [-ε,ε]. A decoder is any real function of that single observation. The target is E[1/(2−X)]. The attained minimax absolute error is 0 at ε=0, t/63 at 0<ε<3/4 where M(t)=2ε has exactly one interior root, and 1/63 for every ε≥3/4. The compact maximization defining M can be replaced by an explicit bounded quartic and two short scalar root tests; see Theorem 1.

The freely chosen probe can depend on ε, not on the unseen law or noise. Both endpoints, unnormalized signed competitors, the physical-interval amplitude bound and unconstrained decoders are included. Closed error intervals and equality at threshold are included. This does not assert unique probe coefficients, efficiency of a numerical decoder, a numerical phase-transition certificate, differentiability at the switch, adaptive/two-probe optimality, stochastic noise robustness, or a general Hamiltonian/infinite-volume result.

## Files and attribution

- [Zenodo version 1.0 archive](https://doi.org/10.5281/zenodo.25751163): exactly the PDF and source package from the fixed Git commit dbaeba35a31c2f69c1eecb28d8c1636d2a844389. Archival DOI is not peer review.

- [Manuscript](manuscript/note.pdf) · [TeX](manuscript/note.tex).
- [Proof map and clean rebuild](verification/README.md) · [source](lean/) · [checksum list](verification/SHA256SUMS).
- [Rights and attribution](NOTICE.md). Existing rights are not replaced.
- Literature: V. Markov's classical quartic and its alternation nodes are written explicitly by [Shadrin, §1.4, Eq. (1.2)](https://www.damtp.cam.ac.uk/user/na/people/Alexei/papers/markov.pdf); [Gusev](https://www.mathnet.ru/eng/im3406) treats derivative extremals. The scalar optimal-recovery background is cited in the manuscript. No exhaustive novelty/priority claim is made.

**Contributions.** 蒲实（项目维护者／编辑）提供技术整合方向。AI 参与并完善命题构造，补全数学证明与整合推导，构建 Lean 4 形式化，并参与独立复核。Independent AI review and Lean kernel verification do not constitute independent human peer review or approval by a journal.

