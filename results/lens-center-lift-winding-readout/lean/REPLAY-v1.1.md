# Project technical note #12 — neutral one-query Wilson paths, source addendum

Scope: the fixed Friedmann–Witten SU(5) flat connection on L(15;1); independently prepared path state and neutral fundamental–antifundamental maximally entangled color pair, unchanged non-winding companion, both color coordinates discarded. The decoder acts on the path and any independent auxiliary reference. This does not establish existence of an experimental probe, phenomenological viability or a complete M-theory compactification.

Raw observations are genuine Kraus Born energies. `FW.singlet_Born` identifies the output probability from the joint amplitudes. `FW.Multi.trace_matrix` identifies each entry of the reduced density matrix. Conclusive outcomes may be a submeasurement, which only enlarges universal bounds. For our actual projections the concrete complementary linear map (I-sum_i P_i) completes the measurement; `completed_Born` gives equality for every input. An inconclusive event can be assigned an arbitrary label.

The input dimension S is arbitrary finite (in particular path × reference with the winding independent of the reference index); all finite convex ensembles use one common decoder. The five-branch root criterion in `five_iff` and `five_iff_cross` is for a *specified pure* joint input. Winding probabilities alone are not a sufficient condition for a fixed mixed state. All budgets are maximum nonnegative winding, not number of physical arms, or number of oracle calls if one implements winding by composition. One shot here means one interrogation with the specified controlled-loop family; it need not be a single traversal of the primitive Wilson loop.

Source map:
- Multi: true branch phases, effect normalization & certainty, ten admissible residues.
- TenBound: prior mean score, pairwise shared doublets, aggregate 4/5 cap, saturation.
- Moments: physical overlap moments, nonzero polynomial/root count, pure degree lower bounds.
- Orthogonal/Cells: finite projection energy identity, concrete complete measurement and spanning cells.
- Fibers: verified distinct residue tables, exact moment condition, mixed lower bound and real witness for each of the two adjoint fibers (w = 1 or 2 mod 3).
- Incoherent: equal five-arm diagonal to the coherent attaining path, but no common five-way perfect decoder.
- Projectors: exact necessary-and-sufficient pure-input five-class moment condition.
- Fourier/Witness: uniform five and fifteen-arm coherent sources, inverse character readout by orthogonal projectors; true scores attained.
- Mixed: finite convex mixtures, necessary winding bounds & 4/5 cap.
- Sharp/Density: actual reduced matrix and Born traces, pure cross-overlap iff and attained minima 12,14.

To check: point MATHLIB_SRC at checkout fc4f59e577feb1a4956671bc04ac18aaaf8cd842 with its matching compiled cache, LEAN_HOME at Lean 4.36.0; execute `./replay-next.sh` with a fresh build path. All original source, evidence and SHA256SUMS files in the v1.0 ZIP remain byte-identical. Only theorem assumptions written in the files and the standard axiom trio (propext, Classical.choice, Quot.sound) are permitted. No native_decide, sorry, axioms, unsafe proofs or precompiled objects are distributed as source.
