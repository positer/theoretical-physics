# Four-level unitary realizations of fixed-fidelity ordering reversals

[Manuscript (PDF)](manuscript/note.pdf) · [Editable TeX](manuscript/note.tex) · [Formal statement](lean/FixedIff.lean) · [Reproduce](verification/README.md)

For three independent Choi parent states of four-level unitaries, produced with the same fixed maximally entangled probe and having nonreal Bargmann product, two devices at the same pairwise fidelity r² can be ordered oppositely by optimal two- and three-slot unambiguous word-discrimination probabilities **if and only if 0 < r < 1/2**. The uniformly chosen words use distinct labels in order. No optimized-probe, adaptive-channel, LOCC or minimum-dimension claim is made.

The [previous note](../three-state-fixed-fidelity-usd) treated unrestricted pure parents and gave a 48-level device pair at r²=91/768. This result realizes the whole admissible interval with dimension fixed at four; it does not claim the earlier optimum formulas anew. The paper gives a local normalized-trace lift and works through the ordering mechanism. Its r=1/3 example has a separate rational check.

`Nielsen.Integrate.fixedFourOperationalReversal_iff` links actual gate unitarity and word POVMs in one Lean 4.36.0 kernel. The first replay and a separate AI-instance cold replay each passed all 28 modules including the 100-declaration axiom audit. This project technical note is not human peer review, an arXiv submission or a priority claim.

**中文摘要。** 先前只能为某个保真度写出一对 48 维器件；这里证明，用同一个最大纠缠输入，四维酉门已足以覆盖发生反序的整个保真度区间 (0, 1/4)。反序比较的是同一保真度下两组器件的排名，不是同一组器件增加一个位置会降低成功率。必要性也允许任意父态相位规范。

See [provenance and attribution](notices/NOTICE.md).
