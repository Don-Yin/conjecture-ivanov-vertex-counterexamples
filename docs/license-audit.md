# License and attribution audit

The [license by material](../LICENSE) applies [Apache-2.0](../LICENSES/Apache-2.0.txt) to Don Yin's original software and [CC-BY-4.0](../LICENSES/CC-BY-4.0.txt) to his original explanatory text and animation. These are separate scopes, not alternative licenses for the whole package.

| Material | Coverage |
| --- | --- |
| Lean code under `lean/` | Apache-2.0. The proofs start from real halfspaces. No certificate file, generated table or external solver output is involved. |
| README, [proof notes](proof.md), [reproduction guide](reproduction.md), this audit, [twelve-dimensional animation](assets/more-than-a-cube.gif) | CC-BY-4.0 for Don Yin's original text and rendered illustration, including the animation artwork reused in the [icon](figures/logo/icon.png), [banner](figures/logo/banner.png) and [share image](figures/logo/socialpreview.png). The scene plots the 4,096 vertices of the twelve-dimensional cube and the 4,352 vertices of the staircase with 22 halfspaces, in a projection chosen for the illustration; it is not a figure from a cited paper. |
| [Exact facet check](../scripts/check-facets.py) and verification workflow | Original checking code: Apache-2.0. The [independently computed count data](verification/facet-counts.json) use CC-BY-4.0. Optional verification with a separately installed Qhull does not redistribute Qhull. |
| [Verification receipts](verification/) | Output of Lean, Lake and standard command-line tools on the files of this package, recorded as produced. |

When sharing CC-BY-4.0 material, credit Don Yin, retain the source and [license link](https://creativecommons.org/licenses/by/4.0/), and indicate any changes. The animation renderer requests Helvetica for its labels. The GIF and PNGs contain pixels, not font software; the exact fonts used for every glyph and the share-image lettering are not established by those files. The artwork grant does not cover font files, third-party layers or trademarks. Private rendering sources are not part of this package. The package contains no font files or compiled binaries.

AI tools assisted with the search and preparation of the Lean verification.

## Origin of the Lean declarations

Four modules reuse declarations from Don Yin's six-dimensional package [conjecture-ivanov-vertex-bounds-6d v1.0.0](https://doi.org/10.5281/zenodo.24627133), licensed there under Apache-2.0. The declarations and their proofs are unchanged. The library prefix is `IvanovVertices` instead of `Primitive6D`, so both libraries can be imported together.

| Module here | Origin in the six-dimensional package | Change |
| --- | --- | --- |
| [`Basic`](../lean/IvanovVertices/Basic.lean) | `Vect` from `Primitive6D.Reduction`; `PairParam` and `pairBody` from `Primitive6D.PairCoordinates` | Three definitions collected in one module. The six-dimensional theorems of both source modules are omitted. |
| [`LineIncidence`](../lean/IvanovVertices/LineIncidence.lean) | `Primitive6D.LineIncidence`, whole module | Namespace and import. |
| [`PairCorners`](../lean/IvanovVertices/PairCorners.lean) | `Primitive6D.PairCorners`, whole module | Namespace and import. |
| [`IncidenceBudget`](../lean/IvanovVertices/IncidenceBudget.lean) | `IncidenceBudget` and `budgetBound` from `Primitive6D.IncidenceBudget` | Namespace and import. `vertexCount_congr` and `facetBudget` are omitted. |

Each of these four files states its origin in its opening comment. The remaining modules in this package are not part of the six-dimensional release.

## Sources and dependencies

[Illya Ivanov, Conjecture 6](https://arxiv.org/html/2607.08944v1#Thmtheorem6) poses the question. [Yury Ustinovsky, Definition 1 and Theorem 3](https://arxiv.org/abs/0909.1050v1) defines the double of a simple polytope and relates its face numbers to those of the original. [A. Bahri, M. Bendersky, F. R. Cohen and S. Gitler, Construction 2.2 and Theorem 2.4](https://arxiv.org/abs/1011.0094v3) give the polytopes obtained by splitting chosen facets, and attribute the underlying simplicial wedge to J. S. Provan and L. J. Billera. The [proof notes](proof.md#prior-work-and-attribution) state what each source contributes. These are attributions of mathematical results. No article text, figure or table from those works is bundled, and their work is credited, not relicensed.

[Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and [Lean 4.33.1](https://github.com/leanprover/lean4/tree/v4.33.1) carry their own Apache-2.0 terms. Package sources, caches and binaries are not bundled. Their terms are not changed by this project's licenses.
