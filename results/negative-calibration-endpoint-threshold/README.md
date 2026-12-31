# When Two Endpoints Certify Minimax Regret

**Version 1.1 — project technical note.** Maintainer/editor: Pu, Shi.

**Zenodo archive (v1.1):** [DOI 10.5281/zenodo.25834377](https://doi.org/10.5281/zenodo.25834377), [all versions](https://doi.org/10.5281/zenodo.25827824). The public PDF and source ZIP were re-downloaded and verified against the [fixed publication commit](https://github.com/positer/theoretical-physics/tree/bfc9ea10ba0c9bf397e00add333738279901897e/results/negative-calibration-endpoint-threshold), including every internal checksum.

For the specified four-category signal laws P=(27,9,9,3)/48 and Q=(28,8,8,4)/48, three independent ordered target observations with signal probability 1/3, unit signal-flag sensitivity, and a common unknown background flag probability p=λ/2∈[0,1/6], add m independent known-negative control flags of the same probability p. For **every** randomized rule on the full target and calibration words, the maximum TV-contrast regret over the two nuisance endpoints is at least B_m = 13·31(5/6)^m/[248832(13+31(5/6)^m)]. This is exactly the full-continuum minimax regret when 0≤m≤7 (oracle-relative equal-prior excess error is B_m/2).

For each integer m≥8, a stronger rule-independent lower bound L_m>B_m is given by A=-g(1/1000)/248832, H=31/248832, z=(5/6)/(999/1000), g(p)=576p²+168p−13, L_m=A H z^m/(A+H z^m). It uses p=1/1000 and p=1/6, i.e. λ=1/500 and λ=1/3. This establishes failure of the original two-endpoint *certificate*. On its own it is a strict lower bound, not an exact value for m≥8. No positive gap uniform in m is asserted.

## The exact finite-m result added in version 1.1
Let D=248832, a(p)=max(−g(p),0), b(p)=max(g(p),0), and K be the count of positive flags among the m independent known-negative controls. For 0≤t≤m+1 define φ_t(k)=max(0,min(1,t−k)) and A_t(p)=E_p[φ_t(K)]. Set
```
N_m(t) = max_{0≤p≤1/6} a(p)(1−A_t(p))
P_m(t) = max_{0≤p≤1/6} b(p) A_t(p).
```
For every finite m there is a unique balanced threshold 0<t<m+1 satisfying N_m(t)=P_m(t)=V>0. The exact minimax TV regret is V/D. An optimal rule uses the common oracle sign off the twelve-word event E, and on E decides Q with probability φ_t(K). Opposite-sign nuisance values x<y attaining the envelopes give a lower bound of V/D on the maximum of the two regrets for **every** admissible full-record randomized rule. This is an implicit exact scalar characterization, not just a threshold-subclass optimum or a numerical approximation.

The unique balanced threshold parameter satisfies 0<t<1 for m≤14, t>1 for m≥15, and specifically 1<t<2 for m=15. Thus the optimal calibration-count boundary first shifts from randomizing at zero to randomizing at one at the fifteenth control. The comparison uses exact rational upper bounds on the entire parameter interval and exact witness lower bounds, not numerically sampled maxima. This threshold change is different from the seven/eight endpoint-certificate transition. For all 0≤m≤14, put C_m=P_m(1)>0 (distinct from the original lower bound B_m). The balance has the explicit scalar-maximum formula t=max_{p∈[0,1/6]} a(p)/(C_m+a(p)(1−p)^m), and the exact minimax TV regret is t C_m/D.

Version 1.1 extends the same technical note; its [version 1.0 DOI](https://doi.org/10.5281/zenodo.25827825) and [fixed Git snapshot](https://github.com/positer/theoretical-physics/tree/b95ff65c3aed383921253ecee74cd1ae6690efae/results/negative-calibration-endpoint-threshold) remain immutable references. Neither the general threshold/minimax machinery nor a general asymptotic rate is claimed as a new result. There are no physical detector implementation or M-theory claims.

## Materials
- Manuscript PDF and TeX source in `manuscript/`.
- Lean sources, fixed toolchain and dependencies in `lean/`.
- Replay guide, theorem map and verification manifest in `verification/`.

The original finite certificate proof uses Lean 4.36.0 at Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The new theorem `AllCal.actual_all_m` uses the actual full observation and calibration word types and is kernel-checked with the same dependencies. It does not assume a finite grid of nuisance parameters, nor rely on a simulation or threshold-only restriction on the competitor. The old formal result uses exact nonnegative Bernstein-basis expansions to verify the m≤7 inequalities. The new argument uses a wordwise monotone likelihood-ratio inequality, an exact full-word regret reduction, compactness, and a continuous crossing of two loss envelopes. Version 1.0 independently replayed 22 units and audited 214 named declarations. The version 1.1 extension independently replayed 20/20 units (19 mathematical units and its audit), reusing 11 mathematical units and adding eight, with 87 new named declarations including 67 theorems. The extension audit covers 264 declarations, with only the standard axioms `propext`, `Classical.choice`, `Quot.sound`. The versions share declarations and their counts must not be added. Both replay chains are retained. Uniqueness applies only to the balancing threshold parameter. No uniqueness of the original full-record optimizer, monotonicity between successive optimal thresholds, or asymptotic rate is claimed.

## Prior research and limitations
Karlin–Rubin (1956), Theorem 1 and §6 Theorem 9, [doi:10.1214/aoms/1177728259](https://doi.org/10.1214/aoms/1177728259), is direct classical precedent for monotone likelihood-ratio decision rules and two-point least-favorable constructions. Stoye (2009), Prop. 1, [doi:10.1016/j.jeconom.2009.02.013](https://doi.org/10.1016/j.jeconom.2009.02.013); Tetenov (2012), §4.1, [doi:10.1016/j.jeconom.2011.06.013](https://doi.org/10.1016/j.jeconom.2011.06.013); Hirano–Porter (2009), [doi:10.3982/ECTA6630](https://doi.org/10.3982/ECTA6630). The approach of balancing weighted worst-case regrets and using randomized threshold rules is established literature. This note treats a particular nonlinear loss and separate calibration experiment, not a priority claim for general minimax methods. The related [hard per-snapshot readout threshold note](https://github.com/positer/theoretical-physics/blob/main/results/hard-flag-threshold-common-shock/README.md) ([doi:10.5281/zenodo.25755594](https://doi.org/10.5281/zenodo.25755594)) has a calibrated, distinct model; its threshold is not an input to the present theorem.

Pu, Shi provided technical integration direction as project maintainer/editor. AI participated in and refined proposition construction, completed and integrated mathematical proofs, developed Lean 4 formalizations, and performed independent checks. This project technical note is not human peer review or institutional endorsement.

Existing source rights and original licenses are retained. No new reuse license is granted by implication.

[Rights and attribution](NOTICE.md) · [Proof coverage and reproducibility](verification/README.md) · [Checksums](verification/SHA256SUMS)

