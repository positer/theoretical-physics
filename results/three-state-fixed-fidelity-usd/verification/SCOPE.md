# Independent cold review: three-state, fixed-fidelity, no-repetition USD

Subject: `Nielsen-three-state-USD-phase-Lean4-full-v1.zip`, 82,362 bytes, SHA-256 `00d00cc3bf03607d3264de9f178ffc6430a4817708fe8442023c8439ac70fe7f`. AI cold review, not human peer review, experimental demonstration, journal decision or priority certification.

## 中文结论与核验范围

这里比较的不是两台未知黑箱的最佳探针，也不是同一台设备的两次概率大小。对于三条满秩纯态分支，固定两两保真度 r²，两个任务分别给出不放回的有序二字/三字，先验相等、标签隐藏，允许无误判的联合测量。改变三阶环相时，两组真复父态的双槽和三槽最优成功率能严格反序，当且仅当 0<r<1/2。每组态自身反而始终 P₃>P₂（r>0）。

冷审核对了物理效应、谱约化、满秩和真复两个不同的定义域、四段单调性、双向提升到物理输入、同目标维 48 的固定 Choi 实例；未发现这条主链的数学偷换。三维一般父态的连续存在定理不是每个半径都有整数重数的有限 Choi 器件。实重叠部分、全长行列式、反对称特征支和一般对称 USD 均有已知出处；不据此认定首创。独立程序从门矩阵重新算了 252 个主子式，未借用原作者或早期纸审的有限验证。

## Model and theorem match (source inspection as well as compilation)

1. `Nielsen.Measure.realize` constructs ambient-space effects including the complement of the signal span. `Nielsen.Discriminate.Achieves` quantifies positive conclusive effects and a positive inconclusive effect summing to identity; Born probabilities vanish on every wrong hidden word. `CyclicOperational.pairs/triples` literally multiply components from separate physical copies, indexed by distinct ordered labels; `pairs_exhaust/triples_exhaust/distinct_slots` cover the six words exactly. `LoopPaper.Tests` combines an attained constant per-word success with an upper bound on the average of **every** feasible six-tuple. No channel-probe optimization, extra label register, locality assumption, or arbitrary prior is present.
2. `GaugePhysical.canonical/invariance` normalize the three equal-magnitude edges to one cyclic (z) by a diagonal unitary on the parent column labels and preserve all Born success tuples. `PhaseSpectrum.rows` evaluates the old physical Gram's Fourier values (two tasks, six modes each). `minRows/minPerm/allParents` sort the three characteristic roots without assuming sorted modes, and the full original Tests predicate gives (P₂=min(ab,(2a²+bc)/3)), (P₃=abc). `PhaseMain.gaugeChar` restores the original characteristic polynomial. No assumed formula for a physical optimum is used as the conclusion.
3. `PhaseOrder.domain` initially ranges over the ordered spectral locus `Pt`; `parentGram/radius/realize` supply real *existence* by constructing generally complex three-dimensional Fourier amplitudes, not by assuming physical realizability. `rangesLow/rangesHigh` give the closed or half-open full-rank range. `realGauge_iff` is about three independent unit phases, with no relabelling or conjugation; `genuineRange` gives the strict end exclusions for a canonical sorted parent. For the actual labelled input, (D=1-3r²+2Re Δ) and (|Δ|=r³); thus (Im Δ ≠ 0) removes exactly the real-cycle endpoints of the positive range. (D) determines the ordered spectrum at fixed (r), **not** the oriented gauge orbit. Below one half the full-rank endpoints can exist but are not genuine; at and above one half (D=0) stays excluded.
4. `peak/peakRegime`: unique interior peak and S→A switch for (0<r<1/5); `middleRegime/largeSector`: global strict decrease for (1/5≤r≤1/4); `troughRegime/troughValues`: strict decrease then increase for (1/4<r<1/2), unique cut (c=3/2) with (D=9(1-4r²)/8); `highRegime`: strict increase on positive spectra for (1/2≤r<1). Uniqueness of the valley follows from `rightIff/extOfD`; global strict variation concerns (D), not the signed phase.
5. `PhaseMain.PhysicalReversal` quantifies two finite-dimensional normalized, full-rank actual physical parents of the same overlap magnitude, both satisfying Im Δ≠0, plus the two operational Tests and strict crossed inequalities. `physicalReversal_iff` proves exactly existence iff (0<r<1/2) for (r≥0); necessity is unrestricted over the finite parent model, sufficiency constructs two qutrit pure-state triples. It does **not** claim a fixed-Choi family for every real radius. `strictlyMore` gives (P₃>P₂) for each individual full-rank parent with (r>0), including real-cycle parents; reversal compares different devices, not probabilities on one device.
6. `ChoiDevice.gate/gate_power/unitaries/choi` really use three diagonal unitaries (I,U,U²) and entries of their normalized vectorizations; receiver accesses only these vectors (fixed maximally entangled probe). `realDeviceInput/example48`: dimensions (5+21+22=6+17+25=48) on the target, not the squared Choi space or the joint word space; equal fidelity (r²=91/768), optima ((105/256,1155/2048)) and ((51/128,1275/2048)). I independently regenerated the 48 diagonal entries, traced all Gram overlaps, formed the four word Grams in the ring of Eisenstein integers, and checked all 252 nonempty principal minors of the shifted matrices and their zero determinants. Im Δ/√3 equals −17/4608 and −209/9216. These finite checks corroborate the witness, not the continuum theorem.

## Scope for a manuscript

Only the above claims are covered by the source package. No universal rational-radius Choi family, classification of radii by field norms, dimensional minimality, LOCC equality, arbitrary priors, optimal discrimination of black-box channels, manufacturing or physical experiment. Do not label every aside of the previous 7-file private draft a named Lean theorem: in particular its additional dimensions 18/30, explicit rational parametrization of the switching peak and multiplicity/derivative remarks are not new standalone end theorems here. Conjugate cycles are indistinguishable to these two optima without becoming labelled-phase-equivalent. The branch realization includes complex amplitudes; “real device” means explicitly specified physical input, not real-valued Gram data.

## Attribution independently checked

- [Murshid–Gupta–Bandyopadhyay, arXiv:2612.40653v1](https://arxiv.org/html/2612.40653v1): Prop. 6 proves the full-length determinant for every linearly independent parent set; Lemma 9, equation (44), already gives the exterior-product eigenvalue (including (ab) for two slots); Prop. 5 presents bounds in the negative real case.
- [Murshid–Gupta–Russo–Bandyopadhyay, arXiv:2506.20560v3](https://arxiv.org/html/2506.20560v3), equation (38), already lists the real-overlap two-slot six-mode spectrum; the positive-real task there also has a locality result which is not asserted for these genuinely complex ensembles.
- [Public project note, all (N≥3) for negative real (k=2)](https://github.com/positer/theoretical-physics/blob/main/results/negative-overlap-two-slot-usd/README.md), verified README Git blob `1199fe2ba451b4ceaa127b05425c0d6c57563611`; explicitly credit this project precedent rather than deriving a priority claim from the present formalization.
- [Chefles–Barnett](https://arxiv.org/abs/quant-ph/9807023) and [Eldar](https://arxiv.org/abs/quant-ph/0206093) already treat symmetry/optimal USD and its SDP. [Jozsa–Schlienz](https://arxiv.org/abs/quant-ph/9911009) is a prior three-state distinguishability reference, not the no-repeat two-slot phase diagram. A bounded independent primary-source search did not establish, and cannot certify, worldwide priority.
- Preserve the supplied upstream comparison-license notice and attribution if redistributing material, including positive-real comparison provenance (the-omega-institute/trureturing, commit `0ebbadbe2d10135cde8e8af678c1aa70e8211b99`). No changes were made to the frozen project and nothing was externally published.

## Reproducible evidence

`cold/replay.log` lists the actual frozen-module exit codes; `cold/source-checks.log` verifies the frozen file manifest. The independent historical audit compared both frozen archives. The public-source replay validator in this partition checks the published source manifest, compiled input bytes, declaration counts and both independent axiom logs, without requiring the private predecessor archives. `cold/witness48-independent.py` is the independent finite witness test; it needs only Python's standard library. The two reviewer-only integration probes, if included with their compiler log, are supplementary and not counted among the authored 92 or the inherited 237. Lean 4.35.0 / Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679 and eight git dependencies all matched the pinned clean upstream revisions. Upstream toolchain/mathlib oleans were trusted as cached; no project olean was reused, and no large download was made.

**审计裁定：PASS（限定结论）**。独立全量重放 2026-12-27 12:53:03–12:56:42 UTC，单核、低优先级、全新空构建、串行且禁用旧项目缓存复用；38/38 单元退出 0，脚本退出 0，独立白名单检查退出 0。旧 237 项（138 个 theorem）和新 92 项（66 个 theorem）均与从源码另行提取的名称/类别相合；新旧公理日志与冻结件逐字节一致，只有 propext、Classical.choice、Quot.sound。每个项目模块的独立编译日志在 cold/module-logs/，空日志表示无诊断信息，该模块退出码以 replay.log 为准。

针对容易混淆的物理端点，独立写了两条端到端 Lean 测试并实际编译通过：`ColdReview.genuinePhysicalInterval` 直接在原始有限维矩阵（不是代理谱）上给出真复、满秩、原 Gram 行列式等于 d 的存在性，当且仅当 d>0 且 D₋<d<D₊；`ColdReview.strictlyBetterOnEveryParent` 在所有实际满秩归一化等模父态、实际测量最优值上给出严格 P₂<P₃。两条仅依赖同一组三个公理，不计入作者 92 项。可用以下步骤另行复查（冷编项目先按原包说明运行，勿设置 REUSE_VERIFIED_LEGACY）：

```sh
# MATHLIB, LEAN_HOME and BUILD are absolute paths; BUILD initially empty.
export PATH="$LEAN_HOME/bin:$PATH" LEAN_NUM_THREADS=1
unset REUSE_VERIFIED_LEGACY LEAN_PATH
bash ../lean/replay.sh | tee replay.log  # use set -o pipefail in bash
python3 validate-public-replay.py ../lean "$BUILD" replay.log
MP="$(cd "$MATHLIB" && lake env printenv LEAN_PATH)"
LEAN_PATH="$BUILD:$MP" lean cold/ReviewerBridge.lean
python3 cold/witness48-independent.py
```

验证哈希：原包 SOURCE-SHA256 `2f700b4d65ed1101505e91de6e8043acd58564b3e34b5ffe331248fff352bcc3`；独立旧公理日志 `eaa10544400c989c3a00bf9dfb9b5526e0abc2960aa2f8356467e3f478eac1b9`；新公理日志 `7dd42b9e5a6dd8825abac2671b6ea73a2c3f9d3228309fce6557b4b6a29c07e7`；38 单元退出摘要 `9b9d6a3f309559457dfbed4700fad5c3865addaf1b44dc219c29efbce1f2182b`。人工同行评议、外部发表及首创权不在此次验证范围。

## Public release selection

The public `lean/` tree contains all 38 Lean source files byte-for-byte as independently replayed. The source README and replay wrapper were edited for public delivery (including checking the pinned dependency manifest); theory files are unchanged. `frozen-original-SOURCE-SHA256` preserves the historical frozen manifest; `../lean/SOURCE-SHA256` verifies the public tree instead. The `cold/` directory preserves the independent recheck outputs and supplementary tests. The public validator has been run against the actual independently compiled build directory: both complete audits (237 and 92), all 38 exit codes and exact source bytes passed. Its output is in `public-validation.log`. The private predecessor archives are not required for this public validation; their historical hashes are recorded only as provenance. The PDF and TeX in this partition are the final formatted technical note. The project is not claiming human peer review or a journal decision.
