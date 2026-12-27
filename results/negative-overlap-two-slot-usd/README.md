# Sharpness of the two-slot unambiguous discrimination bound for negative equal overlaps

**Project technical note, 2026-12-27, v1.0.** This partition contains one independent, formally verified finite-dimensional quantum-information result. It concerns an ensemble of ordered pairs with distinct parent labels, equal priors, and negative real equal overlap. It proves the upper bound of [Murshid, Gupta and Bandyopadhyay, arXiv:2612.40653v1, Proposition 5](https://arxiv.org/abs/2612.40653v1) is attainable for `k = 2` and every `N >= 3`. The two competing bounds and the general spectral reduction are credited to that work; the underlying crown-line-graph spectrum is classical. This is not a claim about longer sequences, local measurements, arbitrary complex overlaps, or originality of the graph spectrum.

- `manuscript/`: technical note, source and compiled PDF.
- `lean/`: eight exact audited Lean 4 modules, standalone axiom audit, build instructions and dependencies.
- `verification/`: scope, two independent compilation trails, and checksum manifest.

This note was prepared within the `positer/theoretical-physics` project with substantial generative-AI participation in constructing and refining propositions, completing and integrating mathematical proof derivations, constructing Lean 4 formalizations, preparing the text, and independent AI review and compilation verification. Its verification is an actual Lean kernel result and independent model-based cold replay, not human peer review. The project attribution is not a declaration of individual scholarly authorship. No individual author affiliation or email is asserted. No arXiv submission has been made for this release.

Upstream third-party license notices are preserved. There is no new blanket license grant for the manuscript or other project-created material in this release.
