# Local jumps of Busemann functions in uniform last-passage percolation

[Paper (PDF)](paper/UniformJumps-Revised.pdf) · [LaTeX](paper/UniformJumps-Revised.tex) · [Main Lean theorem](formal/Lean/JumpUniformTheorem.lean#L21) · [Proof map in Chinese](formal/PROOF.md) · [Sources and attribution](SOURCES.md)

**Research manuscript, 23 December 2026.** This repository accompanies an AI-assisted study of directed last-passage percolation on the square lattice with independent Uniform[0,1] vertex weights. The manuscript is a working draft without an author byline. It has not been independently peer reviewed.

For a fixed pair of vertices, the Busemann difference has a right-continuous version that is almost surely a step function on every compact interval of interior directions. The number of discontinuities on such an interval has a stretched exponential upper tail. The result holds for the actual directional limits at each deterministic direction. This quantifier allows the two one-sided versions to differ at random jumps.

## What has been checked

| Result | Status | Entry point |
| --- | --- | --- |
| Theorem 1.1. Local finiteness, stretched exponential count tails and all finite moments | Lean | [JumpUniformTheorem](formal/Lean/JumpUniformTheorem.lean) |
| Corollary 1.2. Isolated discontinuities of the direction process | Lean for the process statement. The paper identifies it with the signed-measure condition | [AnnalsCheck](extensions/AnnalsCheck.lean) |
| Section 3.2. Joint counting in a single array | Lean | [Trace counting](formal/Lean/JumpVisitorTraceCount.lean) and [joint visitor bound](formal/Lean/JumpUniformJointVisitor.lean) |
| Section 4.2. Bounds on surviving births | Lean | [Birth counts](formal/Lean/JumpBirthVisitorCount.lean) and [uniform estimates](formal/Lean/JumpUniformBirthBound.lean) |
| Proposition 9.1. Short-interval count intensity | Paper proof | Section 9.1 |
| Theorem 9.2. Spatial lower tail, eventual lower bound and countable dense union | Lean | [Lower tail](extensions/SpatialLower.lean), [density](extensions/SpatialDensity.lean), [iterated-logarithm bound](extensions/SpatialDyadic.lean) |
| Theorem 9.3. Uniform upper tail for long segments | Paper proof | Section 9.3 |
| Proposition 10.1. First absolute moment comparison with (MV76) | Paper proof | Section 10 |

The base theorem has no external hypotheses about scaling, counting, measurability or process convergence. The Lean claims above refer to particular statements and their definitions. The proofs on paper sometimes use a different route. No process-level KPZ universality theorem or general atomless-weight result is claimed here.

## Relationship to earlier work

There is substantial overlap with the public [KPZ universality history](https://github.com/nitromannitol/KPZ-universality-history) materials. The earlier [Theorem 37](https://github.com/nitromannitol/KPZ-universality-history/blob/ed7419db9c4da9d49c153917e5077404b0e557d1/work/numerics-busemann-brownian/camp-c1/notes/moments/finite-angles.md) and [Theorem 38](https://github.com/nitromannitol/KPZ-universality-history/blob/ed7419db9c4da9d49c153917e5077404b0e557d1/work/numerics-busemann-brownian/camp-c1/notes/moments/all-jumps.md) are explicitly conditional and marked as awaiting verification. Section 10 derives their first-moment hypothesis for the uniform law. A bound for each fixed moment order does not on its own give the quantitative growth in the order needed for a stretched exponential tail.

The December 21 working draft cited in the paper already proposed the quantitative jump argument. This repository supplies a uniform-law treatment, formal proofs of the specified results and reproduction materials. It makes no claim of priority. See [SOURCES.md](SOURCES.md) for methods, software origins, licensing and AI contributions.

## Reproduce the proofs

Use Python 3.10 or later and the Lean 4.36.0 toolchain pinned in [lean-toolchain](formal/Lean/lean-toolchain). Keep the [Mathlib manifest](formal/Lean/lake-manifest.json) fixed. From the repository root, run the following commands in a fresh checkout.

```sh
cd formal/Lean
lean --version
lake exe cache get
cd ..
python3 rerun.py --jobs 4 --fresh
cd ..
python3 extensions/checkExtensions.py formal
```

The first build uses a fresh object directory. It reads the dependency order, checks digests, compiles the base proof and runs the kernel replay of the main module when `--fresh` is present. The second script compiles the extension modules into a temporary directory and checks each new module with its imports loaded. With an existing cache pass `--packages /path/to/.lake/packages` to both scripts. For multiple base builds select one with `--objects formal/replay-EXAMPLE/objects` on the extension command.

The [base record](formal/verification.json) covers 937 project modules and two audit entries in two builds. The fresh replay of the main theorem reached 916 project modules. The [extension log](extensions/audit-clean-from-archive.log) contains the declarations and axiom output for the process and spatial results. The [second log](extensions/audit-independent.log) has the same bytes. The eight extension and audit modules were checked against both base builds. The central audit checks 24 distinct axiom sets for exactly `propext`, `Classical.choice` and `Quot.sound`. Both builds used the same Lean kernel.

For the exact base distribution cited in the paper see [the archived ZIP](archive/KPZ-Uniform-Jump-Theorem-20261223.zip). The repository also contains its Lean sources in searchable form. Run `shasum -a 256 -c SHA256SUMS` from the repository root to check the published files.

## Typeset the paper

The [single TeX source](paper/UniformJumps-Revised.tex) contains the figure and references. Install the [aomart class](https://ctan.org/pkg/aomart) and an up-to-date TeX Live distribution. Run pdfLaTeX three times inside the paper directory.

```sh
cd paper
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error UniformJumps-Revised.tex
done
```

## 中文说明

研究对象限定为独立均匀顶点权重。第 1.1 定理的局部跳跃结论与第 9.2 定理的长区间下界已通过 Lean 检验。第 9.1、9.3 和 10.1 的结论目前有纸面推导。本文没有主张首次解决跳跃条件，也没有证明过程级 KPZ 强普适性。请结合[来源和贡献说明](SOURCES.md)与[形式化导读](formal/PROOF.md)阅读。
