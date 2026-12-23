# Uniform 顶点权重下的 Busemann 跳跃定理

本地复核版 · 2026-12-23

## 先读这三处

- [主定理](Lean/JumpUniformTheorem.lean) 第 21 行的 `KpzJumpAudit.FiniteLPP.uniform_jump_theorem` 没有前提。它在同一个 iid Uniform[0,1] 数组上构造一族实际 Busemann 极限及联合可测的右连续版本，并证明局部有限跳跃、拉伸指数尾界与所有非负实数阶矩。
- [独立导入测试](Lean/TheoremAudit.lean) 逐项检查公理，随后按论文的空间下标检验高度差过程、可测计数和实际不连续点的尾界。Lean 打印的完整类型与公理见 [TheoremAudit.log](logs/TheoremAudit.log)。
- [证明导读](PROOF.md) 从同一环境的联合计数到任意固定端点对的跳数，列出关键估计及其对应模块。

## 结论范围

本证明对应交接稿定理 1.1 的局部跳数命题，权重分布限定为 Uniform[0,1]。对任一固定紧斜率区间，格点增量的常数可对所有格点取同一组。对任一固定端点对，常数可依赖端点及所选紧区间。按方向取区间时必须在 (0,1) 内。尾界为 P(N ≥ z) ≤ C exp(−γ z^β)，其中 C、γ、β 均严格为正。N 数闭区间中的真实不连续点。两个右连续版本在确定参数上均为原极限的修改，斜率与方向的单侧约定相反。

这项结果没有处理一般有界无原子分布、随空间间距 L 一致的最优增长率、过程级 KPZ 强普适性或向有向景观的收敛。核验采用 Lean 自带的内核，尚无另一套独立内核或外部同行的复审。这里没有给出优先权、原创性或可投稿性的判定。

## 阅读索引

| 目标 | 入口 |
|---|---|
| 交接时访问窗估计 | [VisitorAudit](Lean/VisitorAudit.lean) 和 [输出](logs/VisitorAudit.log) |
| 原数组上可测中段计数与联合 packing | [JumpVisitorTraceCount](Lean/JumpVisitorTraceCount.lean)、[JumpJointPackingTransfer](Lean/JumpJointPackingTransfer.lean)、[JumpUniformJointVisitor](Lean/JumpUniformJointVisitor.lean) |
| §4.2 局部与网格出生点界 | [JumpUniformBirthBound](Lean/JumpUniformBirthBound.lean) 中的 uniform_local_birth_bound、uniform_birth_grid_power、uniform_birth_grid_estimate |
| 右连续修改、可测计数与纯跳性 | [JumpUniformJumpCount](Lean/JumpUniformJumpCount.lean)、[JumpUniformJumpProfile](Lean/JumpUniformJumpProfile.lean)、[JumpUniformJumpMass](Lean/JumpUniformJumpMass.lean) |
| 标记存活与跳数期望 | [JumpMarkedGridLifetime](Lean/JumpMarkedGridLifetime.lean) |
| 年龄窗及全网格的联合尾界 | [JumpTubeBand](Lean/JumpTubeBand.lean)、[JumpTubeGridSum](Lean/JumpTubeGridSum.lean)、[JumpUniformStretched](Lean/JumpUniformStretched.lean) |
| 固定端点对、方向反序与例外方向 | [JumpPairTheorem](Lean/JumpPairTheorem.lean)、[JumpPairStretched](Lean/JumpPairStretched.lean) |

## 固定版本与核验记录

| 项目 | 值 |
|---|---|
| nitromannitol/KPZ-universality-history | `cccffc1a6f193565ca5903efbc8877f73326080e` |
| Lean | 4.36.0，`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| 交接包 | KPZ_Lean_Full_Local_Handoff_20261223.zip |
| 交接包 SHA-256 | `93d4cc26b94afc034e242e403a26752ce8e81e10db5e6ce1ac70abb0cb206af0` |
| 源码 | 316 个原仓库 LPP 模块、511 个逐一核对哈希的交接模块、110 个新增模块 |
| 入口测试 | 另有 VisitorAudit.lean 和 TheoremAudit.lean 两个导入测试，不计入 937 个模块 |

所有 937 个模块均经原生 Lean 按依赖顺序编译，并在空的本地构建目录重建。第二次只复用了固定工具链与第三方依赖，未加入首次构建的项目对象搜索路径。首次与复建各模块的源文件、日志及编译产物哈希分别见 [modules.json](modules.json) 和 [recheck/results.json](recheck/results.json)。TheoremAudit 在第二次构建结束后单独导入重建产物，其结果见 [复核记录](recheck/TheoremAudit.log)。

`leanchecker --fresh -v JumpUniformTheorem` 在空环境重放主入口与其传递依赖，含本包内的 916 个模块。另有 21 个交接模块独立完成编译，主入口无需导入它们。退出状态见 [fresh.exit](logs/JumpUniformTheorem.fresh.exit)。主定理、公理入口及访问窗估计只使用 propext、Classical.choice、Quot.sound。部分打开 Classical 命名空间的日志把 Classical.choice 打印成 choice。历史源码中保留了原有的 linter 警告。汇总见 [verification.json](verification.json)。

## 在新目录复验

使用 Python 3.10 或更高版本及指定的原生 Lean 4.36.0。解压到专用新目录，保留 Lean/lake-manifest.json。以下命令在解压目录执行。首次获取依赖和 Mathlib 编译缓存需要网络。

```sh
cd Lean
lean --version
lake exe cache get
cd ..
python3 rerun.py --jobs 4 --fresh
```

若本机已有与清单完全相符的第三方包及编译缓存，可离线使用以下命令，把路径换成这九个包的共同父目录。

```sh
python3 rerun.py --packages /path/to/.lake/packages --jobs 4 --fresh
```

脚本首先校验 SHA256SUMS 与源码顺序，然后在全新 replay-* 目录生成对象和日志。--jobs 控制并发模块数。--fresh 最后重放主定理，其耗时可能与编译相近。源文件可独立核对，平台不同时编译产物的哈希不必相同。包内不带已有项目的 .olean、工具链二进制或 Mathlib 缓存。上游代码的许可与署名见 [UPSTREAM-LICENSE.md](UPSTREAM-LICENSE.md)。
