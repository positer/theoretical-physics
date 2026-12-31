# When Two Endpoints Certify Minimax Regret

**Version 1.0 — project technical note.** Maintainer/editor: Pu, Shi.

**Zenodo archive (version 1.0):** [DOI 10.5281/zenodo.25827825](https://doi.org/10.5281/zenodo.25827825). The archived source is the [fixed publication commit](https://github.com/positer/theoretical-physics/tree/b95ff65c3aed383921253ecee74cd1ae6690efae/results/negative-calibration-endpoint-threshold).

For the specified four-category signal laws P=(27,9,9,3)/48 and Q=(28,8,8,4)/48, three independent ordered target observations with signal probability 1/3, unit signal-flag sensitivity, and a common unknown background flag probability p=λ/2∈[0,1/6], add m independent known-negative control flags of the same probability p. For **every** randomized rule on the full target and calibration words, the maximum TV-contrast regret over the two nuisance endpoints is at least B_m = 13·31(5/6)^m/[248832(13+31(5/6)^m)]. This is exactly the full-continuum minimax regret when 0≤m≤7 (oracle-relative equal-prior excess error is B_m/2).

For each integer m≥8, a stronger rule-independent lower bound L_m>B_m is given by A=-g(1/1000)/248832, H=31/248832, z=(5/6)/(999/1000), g(p)=576p²+168p−13, L_m=A H z^m/(A+H z^m). It uses p=1/1000 and p=1/6, i.e. λ=1/500 and λ=1/3. This establishes failure of the original two-endpoint *certificate*, not an exact minimax value or optimized decision rule for m≥8. It asserts no uniform positive gap in m, asymptotic minimax rate, novel general minimax principle, physical detector implementation, or M-theory result.

## Materials
- Manuscript PDF and TeX source in `manuscript/`.
- Lean sources, fixed toolchain and dependencies in `lean/`.
- Replay guide, theorem map and verification manifest in `verification/`.

The full finite result was independently replayed in Lean 4.36.0 at Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. All 22 units (21 proof units and the audit unit) completed successfully; audit covered 214 named declarations, including 68 new declarations (47 theorems) relative to the previous internal source. Only the standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` were reported. Counts include support statements and finite polynomial certificates, not independent scientific discoveries. See the proof map for the actual formal theorem statements. The manuscript proof uses derivatives for the finite-range optimizer; Lean independently checks the same inequalities by exact nonnegative Bernstein-basis expansions. There are no sampled-nuisance approximations in the proof.

## Prior research and limitations
Stoye (2009), Prop. 1, [doi:10.1016/j.jeconom.2009.02.013](https://doi.org/10.1016/j.jeconom.2009.02.013); Tetenov (2012), §4.1, [doi:10.1016/j.jeconom.2011.06.013](https://doi.org/10.1016/j.jeconom.2011.06.013); Hirano–Porter (2009), [doi:10.3982/ECTA6630](https://doi.org/10.3982/ECTA6630). The approach of balancing weighted worst-case regrets and using randomized threshold rules is established literature. This note treats a particular nonlinear loss and separate calibration experiment, not a priority claim for general minimax methods. The related [hard per-snapshot readout threshold note](https://github.com/positer/theoretical-physics/blob/main/results/hard-flag-threshold-common-shock/README.md) ([doi:10.5281/zenodo.25755594](https://doi.org/10.5281/zenodo.25755594)) has a calibrated, distinct model; its threshold is not an input to the present theorem.

Pu, Shi provided technical integration direction as project maintainer/editor. AI participated in and refined proposition construction, completed and integrated mathematical proofs, developed Lean 4 formalizations, and performed independent checks. This project technical note is not human peer review or institutional endorsement.

Existing source rights and original licenses are retained. No new reuse license is granted by implication.

[Rights and attribution](NOTICE.md) · [Proof coverage and reproducibility](verification/README.md) · [Checksums](verification/SHA256SUMS)
