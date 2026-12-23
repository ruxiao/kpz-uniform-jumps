# Sources, attribution and verification scope

The manuscript is a revision of an unpublished AI-generated working draft, *Busemann jumps and geodesics through a point in planar last-passage percolation* (21 December 2026). That draft already proposed a stretched exponential tail, a birth representation, counting with two outer intervals, spatial estimates and localization by resampling. The current manuscript specializes the model to independent uniform vertex weights, reorganizes the argument and supplies detailed finite-scale proofs. The paper's AI use declaration identifies the roles of OpenAI ChatGPT and Codex agents. Neither the existence of code nor a successful check decides priority, authorship or suitability for publication.

## Prior mathematical arguments

The work makes substantive use of the research program of Ahmed Bou-Rabee, Zongrui Yang, Lingfu Zhang and contributors. The [KPZ universality history repository](https://github.com/nitromannitol/KPZ-universality-history/tree/cccffc1a6f193565ca5903efbc8877f73326080e) describes the AI-generated material and its verification status. The following links identify specific antecedents in the December 12 revision. A commit date and the date material becomes publicly accessible are distinct.

| Earlier material | Relationship to the paper |
| --- | --- |
| [Theorem 29, separation](https://github.com/nitromannitol/KPZ-universality-history/blob/ed7419db9c4da9d49c153917e5077404b0e557d1/work/numerics-busemann-brownian/camp-c1/notes/moments/separation.md) | Deterministic separation and independent replacement in Sections 6 and 7 |
| [Theorem 32, angular counts](https://github.com/nitromannitol/KPZ-universality-history/blob/ed7419db9c4da9d49c153917e5077404b0e557d1/work/numerics-busemann-brownian/camp-c1/notes/moments/angles.md) | Counting in one array with changing means and starts, including the two outer intervals used in Section 3 |
| [Theorem 33, directional jumps](https://github.com/nitromannitol/KPZ-universality-history/blob/ed7419db9c4da9d49c153917e5077404b0e557d1/work/numerics-busemann-brownian/camp-c1/notes/direction/jumps.md) | Conditional local step functions and moment estimates |
| [Theorem 37, finite jumps](https://github.com/nitromannitol/KPZ-universality-history/blob/ed7419db9c4da9d49c153917e5077404b0e557d1/work/numerics-busemann-brownian/camp-c1/notes/moments/finite-angles.md) | Conditional finite jumps and length-dependent estimates, with averaging over translates relevant to Section 4 |
| [Theorem 38, all finite moments](https://github.com/nitromannitol/KPZ-universality-history/blob/ed7419db9c4da9d49c153917e5077404b0e557d1/work/numerics-busemann-brownian/camp-c1/notes/moments/all-jumps.md) | Conditional estimates for each finite moment order and separation using gaps between means |

Theorems 37 and 38 assume the two-sided stationary first absolute moment estimate (MV76). They count jumps in the horizontal mean parameter. Section 10 explains how the uniform-law estimates give this hypothesis with exponent 1/2 and how the parameters correspond. The direct argument in the manuscript controls dependence on moment order to obtain a stretched exponential tail. The horizontal increments of the earlier estimates and the spatial increments of Section 9 are different observables. We do not certify the earlier conditional arguments here or claim that this is the first proof.

The finite-scale and stationary arguments draw on the public drafts *Strong KPZ universality for last-passage percolation* (16 December 2026) and *The directed landscape for last-passage percolation with general vertex weights* (18 December 2026). See the [research repository and its verification notes](https://github.com/nitromannitol/KPZ-universality). For the original jump condition, see Janjigian, Rassoul-Agha and Seppäläinen, [Geometry of geodesics through Busemann measures in directed last-passage percolation](https://doi.org/10.4171/JEMS/1246), condition (3.5) in the [preprint](https://arxiv.org/abs/1908.09040).

## Code provenance

The base proof is included in a searchable [formal](formal) directory and in the [exact source distribution](archive/KPZ-Uniform-Jump-Theorem-20261223.zip). These represent the same base proof. The ZIP's SHA-256 is `be345e1e53e29a9f807212b608ae3db8eab8e63e715069ab5daf147954d623bd`. Its original README concerns the base theorem only. See [extensions](extensions) for the later results.

| Component | Origin |
| --- | --- |
| 316 LPP modules | Byte-for-byte copies of corresponding files in the [historical Lean library](https://github.com/nitromannitol/KPZ-universality-history/tree/cccffc1a6f193565ca5903efbc8877f73326080e/Lean/LPP) at revision `cccffc1a6f193565ca5903efbc8877f73326080e` |
| 511 Jump modules | The project's earlier Lean handoff. [Source digests](formal/handoff-checksums.txt) use a historical `sources/` prefix for the files now in `formal/Lean/` |
| 110 further Jump modules | Continuation completing the base development, including the common-array counting, transfer and main theorem. The [module manifest](formal/modules.json) and [build order](formal/order.txt) cover all 937 modules |
| Two base audit entries | VisitorAudit and TheoremAudit |
| Eight later extension and audit files | AnnalsCheck, SpatialLemmas, SpatialGrid, SpatialLower, SpatialAsymptotic, SpatialDensity, SpatialDyadic and SpatialAudit |

File counts record provenance. They are not a measure of mathematical originality. New proof files rely on the imported results. The [audit script](extensions/checkExtensions.py) runs the extension checks using a rebuilt base, with the exact Lean release and Mathlib revision described in the [base record](formal/verification.json).

## Licenses and third-party material

The [upstream license](formal/UPSTREAM-LICENSE.md) covers the historical project's text under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under the MIT license, with the exceptions specified there. The text here revises, translates into the present notation, specializes and extends those arguments. Upstream attribution and licensing continue to apply to reused material. No endorsement by earlier authors or repository maintainers is implied.

The imported [FPP](formal/Lean/LPP/Vendor/FPP/LICENSE) and [KLS](formal/Lean/LPP/Vendor/KLS/LICENSE) proofs are under Apache 2.0. Their individual source headers and the [vendor attribution note](formal/Lean/LPP/Vendor/README.md) record their origins and modifications by the upstream project. The licenses here accompany both copies of those sources, including the archived ZIP. No blanket license is assigned here to newly written material.
