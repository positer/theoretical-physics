# Coherent target at arbitrary angle: complete operational manuscript gate

The unchanged donor v1.1 source ZIP SHA-256 is a2763686e5b5859bbd94b399eacb855621148b5be1dce7916bad318cfb4d59ca. The previous v1.1 files are unchanged. The added sources verify **every mathematical conclusion of the January 2 coherent-angle manuscript’s main theorem**, and the sharp unassisted cap below. Public release is subject to separate project review.

## Exact scope and correspondence
TrueScores r 1 R is the unmodified operational API: arbitrary finite normalized mixed inputs, single common contractive detector; the instrument is the actual forgotten 21-setting Fourier channel. No toy score is substituted. R is arbitrary real, t=2π/3−R, c=cos t.

* NAngleGate.true_full, in namespace NTag.Qutrit.Res.Coh: genuine attained e3=(1+√(4−3 max(c,0)²))/3. NAngleCoherent.two_reaches_full: two-level reference achieves that optimum iff c≥0 or c=−1. NAngleCompact.strict_two: when −1<c<0, an attained two-level maximum exists strictly below 1; full reference perfect. NAngleRank.no1, NAngleCompact.strict_one: unassisted perfect discrimination impossible as actual optimum, not merely failure to hit supremum.
* NAngleCoherent.acute_all: if c≥0, b=2√(4−3c²)/3 and the three attained optimal values are max(2/3,1/6+b/2),1/3+b/2,1/3+b/2 respectively. This includes endpoints. NAngleAcute.true_one_blind: on the **full circle** e1=2/3 iff c≥√(7/12). Necessity uses two genuine different-site input/detector constructions, not pointwise pseudo-observations. NAngleEdges.modal_realise establishes phase/amplitude realizability with actual states and common effects.
* NAngleCapEq.cap_iff, cap_phases: stronger sharp bound e1≤5/6 with equality possible exactly at t=π/2+kπ or π+2kπ. The upper bound derives from a genuine instrument-output floor and a sum of three squared symmetric amplitudes. NAngleCapEq.cap_geometry and symmetric_half_witness treat necessity and actual realization.
* NAngleCompact.compact_realised: for every nonzero finite reference, the full mixed/common-effect maximization is genuinely attained by a pure input and single subnormalized effect row. Finite-dimensional compactness and filter compression are proved, not axiomatized. NAnglePerfect.perfect_gram proves every perfect finite ensemble forces a pure component with zero overlap and pairwise orthogonal occupied reference vectors.

## Limits
The exact imperfect two-label value in −1<c<0 is deliberately **not** asserted. Arbitrary p mixtures (p≠1, variable angle) are outside this manuscript. Classical discrimination success equals (1+e)/2 for equal prior but is not the claim that e itself is a probability of correct classification. No actual laboratory device or general Nielsen metric is inferred. Labels in this note are module names; all new Lean constants lie in the NTag.Qutrit.Res.Coh namespace.

## Replay
Set FIXED_ENV to an installation of Lean 4.36.0/Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and pinned dependencies. Run bash replay-coherent.sh > run.log then python check-coherent.py run.log. Build uses a private newly empty module directory; no cached project objects. The check validates every exported declaration's axiom report, and scans for untrusted proof placeholders or native_decide. Lint hints are recorded, not mathematical errors. No toolchain or compiled objects are distributed.
