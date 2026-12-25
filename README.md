<p align="center"><img src="docs/figures/logo/banner.png" alt="" width="100%"></p>

# the vertex bound for primitive polytopes

In twelve dimensions, a primitive polytope with 22 facets has **4,352 vertices**. The cube has **4,096**.

![Two rotating projections sit above counts of the same vertices. The cube fills sixteen blocks of 256, while the primitive polytope fills seventeen. Dark dots trace the extra block.](docs/assets/more-than-a-cube.gif)

Both views show the same vertices. Their twelve coordinates determine the rotating shapes above. Below, each block holds 256 vertices. Follow the dark dots to the one block the cube cannot match.

The construction gives more vertices than the cube in every dimension from twelve onward.

Conjecture: [Ivanov, §1.4, conjecture 6](https://arxiv.org/html/2607.08944v1#Thmtheorem6). Archived halfspace proof (v1.0.0): [10.5281/zenodo.24637820](https://doi.org/10.5281/zenodo.24637820).

The [geometric theorem on this branch](lean/IvanovVertices/PolytopeFacets.lean) counts the 22 facets and 4,352 vertices directly, independently of how the inequalities are listed. In eleven dimensions the construction matches the cube's 2,048 vertices without being an affine cube. Ivanov's illumination theorem is unaffected.

| Read more | |
| --- | --- |
| [Statements, proof and prior work](docs/proof.md) | The halfspaces, the count, what is formal and what is not. |
| [Reproduce the Lean checks](docs/reproduction.md) | Build, [axiom report](docs/verification/axioms.log) and kernel replay, with local receipts. |
| [Licenses](LICENSE) | Don Yin's code: Apache-2.0; original text and GIF: CC-BY-4.0. [Third-party terms](docs/license-audit.md) are unchanged. |
