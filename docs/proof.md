# Statements, proof and prior work

## Setting

A finite system of halfspaces $a_i(x)\le b_i$ in $\mathbb R^d$ is **primitive** here when the origin is an interior point of the intersection, the intersection is bounded, and deleting any single halfspace leaves an unbounded set. This is [`Primitive`](../lean/IvanovVertices/StaircaseGeometry.lean). Vertices are the extreme points of the intersection. Their number is an extended natural number, so an infinite set cannot pass for a small one. An affine cube is the image of $[0,1]^d$ under an invertible affine map.

[Ivanov, §1.4, Conjecture 6](https://arxiv.org/html/2607.08944v1#Thmtheorem6) proposes that a primitive polytope of dimension $d\ge4$ has at most $2^d$ vertices, and fewer unless it is an affine cube. His Remark 3 places the origin in the interior; the definition above includes that convention.

## What Lean proves

Every name below is in the namespace `IvanovVertices.Staircase`.

| Theorem | Statement |
| --- | --- |
| [`elevenWitness`](../lean/IvanovVertices/IvanovCounterexample.lean) | A system of 20 halfspaces in $\mathbb R^{11}$ is primitive, has exactly $2048=2^{11}$ extreme points, and its intersection is not an affine cube. |
| [`twelveWitness`](../lean/IvanovVertices/IvanovCounterexample.lean) | A system of 22 halfspaces in $\mathbb R^{12}$ is primitive and has exactly 4352 extreme points; $2^{12}=4096$. |
| [`not_vertex_bound`](../lean/IvanovVertices/IvanovCounterexample.lean) | It is false that every primitive system in every dimension $d\ge4$ has at most $2^d$ extreme points. |
| [`familyExact`](../lean/IvanovVertices/FamilyStaircase.lean) | For every $k\ge3$ the staircase with $k$ intervals, in dimension $k+2$, is primitive and has exactly $(k+7)2^{k-2}$ extreme points. |
| [`familyNotCube`](../lean/IvanovVertices/FamilyStaircase.lean) | None of these staircases is an affine cube. |
| [`everyDimension_counterexample`](../lean/IvanovVertices/FamilyStaircase.lean) | For every $d\ge12$ there is a primitive system of $2d-2$ halfspaces in $\mathbb R^d$ with exactly $(d+5)2^{d-4}$ extreme points, and $2^d\lt(d+5)2^{d-4}$. |
| [`repeatedPrimitive`, `repeatedVertices`](../lean/IvanovVertices/FamilyProducts.lean) | Repeating a primitive system on $m$ blocks of coordinates gives a primitive system, and the numbers of extreme points multiply. |
| [`power33Exact`, `power33Exponential`](../lean/IvanovVertices/FamilyProducts.lean) | With $m$ copies of the 33-dimensional staircase: $64m$ halfspaces in $\mathbb R^{33m}$, primitive, with exactly $V=(19\cdot2^{30})^m$ extreme points. Thus $8^mV=19^m2^{33m}$ and $V\ge2^m2^{33m}$. |

The eleven-dimensional example has the cube's vertex count without being an affine cube, against the second clause of the conjecture. Each example of dimension $d\ge12$ exceeds $2^d$, against the first.

### Scope

- The results concern these explicit systems. They do not decide the conjecture in dimensions 4 to 10, do not identify the least dimension in which either clause fails, and say nothing about the largest vertex count of a primitive polytope in any dimension.
- The exact counts are exact for the listed systems. The upper bound used to prove them covers interval bundles over a planar base, described below; it is not a bound for all primitive polytopes.
- The product family gives a lower bound that grows like $(19/8)^{d/33}2^d$ along dimensions $d=33m$. No optimal growth rate is claimed.
- Ivanov's Theorem 2 (§1.3) bounds the number of directions needed to illuminate a primitive polytope. One direction can illuminate many vertices, so that theorem is unaffected.
- No priority is claimed for the construction or for a first counterexample. See [prior work](#prior-work-and-attribution).

## The staircase

Fix $k\ge3$, put $T(j)=j(j+1)/2$ and $b_i=T(k)+T(i-1)$. In coordinates $t,u,x_1,\ldots,x_k$ take the $2k+2$ halfspaces

$$t,u,x_1,\ldots,x_k\ge0,\qquad it+u+x_i\le b_i\quad(1\le i\le k).$$

The dimension is $d=k+2$. For $k=9$ the right-hand sides are $b=(45,46,48,51,55,60,66,73,81)$, and for $k=10$ they are $(55,56,58,61,65,70,76,83,91,100)$. The all-ones point satisfies every inequality strictly. Lean translates it to the origin, which changes no normal vector ([`feasible_iff`](../lean/IvanovVertices/StaircaseGeometry.lean)).

### The system is primitive

Row 1 bounds $t$ and $u$, and row $i$ bounds $x_i$, so the intersection is bounded. Deleting the lower bound of a coordinate frees the ray that decreases that coordinate, because every other inequality has a nonnegative coefficient there. Deleting upper row $i$ frees the ray that increases $x_i$, which occurs in no other upper row. [`staircasePrimitive`](../lean/IvanovVertices/StaircaseGeometry.lean) checks the interior point, the bound and all $2k+2$ escapes.

### At least $(k+7)2^{k-2}$ extreme points

Write $w_i(t,u)=b_i-it-u$ for the width of interval $i$ over a base point $(t,u)$. Consider the origin and the points $p_j=(j,T(k)-T(j))$ for $0\le j\le k$. At $p_j$ the width of interval $i$ is $(i-j)(i-j-1)/2$ ([`twice_chain_width`](../lean/IvanovVertices/FamilyStaircase.lean)). It is nonnegative, and zero exactly for $i=j$ and $i=j+1$.

Each of these $k+2$ base points satisfies two tight base inequalities with a nonzero $2\times2$ determinant: both axes at the origin, an axis and an end row at $p_0$ and $p_k$, two consecutive rows at the other $p_j$. Over such a point, set each $x_i$ to $0$ or to its width. The resulting point is extreme. Indeed, an inequality that is tight at an interior point of a segment inside the body is tight along the whole segment. Hence the two base rows pin $(t,u)$, and one lower or upper row pins each $x_i$. Distinct base points, or distinct choices on an interval of positive width, give distinct points ([`table_lower`](../lean/IvanovVertices/StaircaseCorners.lean)).

| Base point | How many | Positive widths | Extreme points over each |
| --- | ---: | ---: | ---: |
| origin | 1 | $k$ | $2^k$ |
| ends $p_0,p_k$ | 2 | $k-1$ | $2^{k-1}$ |
| joints $p_1,\ldots,p_{k-1}$ | $k-1$ | $k-2$ | $2^{k-2}$ |

The total is $2^k+2\cdot2^{k-1}+(k-1)2^{k-2}=(k+7)2^{k-2}$. With $d=k+2$ this is $(d+5)2^{d-4}$, which equals $2^d$ for $d=11$ and exceeds it for $d\ge12$. The counterexamples need only this lower bound.

### At most $(k+7)2^{k-2}$ extreme points

The body is a bundle of boxes. Let $B$ be the polygon of base points $z=(t,u)$ with $t,u\ge0$ and $w_i(z)\ge0$ for every $i$. The fibre over $z$ is the product of the intervals $[0,w_i(z)]$. An extreme point of the body lies over an extreme point of $B$ and is a corner of its fibre, because a corner with fixed endpoint choices depends affinely on $z$ ([`pairExtreme`](../lean/IvanovVertices/PairCorners.lean)).

At an extreme point of $B$ select two tight constraints with independent normals ([`activeBasis`](../lean/IvanovVertices/LineIncidence.lean)). A width whose line is selected vanishes there. So the fibre has at most $2^{k-c}$ corners when $c$ of the two selected constraints are width lines.

Put $q=2^{k-3}$. Charge $3q$ to each selected axis, $q$ to each selected width line, and a further $2q$ when both axes are selected. In the three cases the charge is $8q$, $4q$ and $2q$, which is the largest possible number of corners. A line contains at most two extreme points of $B$ and the two axes meet in one point ([`lineCap`, `pointCap`](../lean/IvanovVertices/LineIncidence.lean)). Summing the charges ([`budgetBound`](../lean/IvanovVertices/IncidenceBudget.lean)) gives at most

$$2(2\cdot3q+kq)+2q=(k+7)2^{k-2}.$$

This argument does not use the values $b_i$. [`planeBaseBound`](../lean/IvanovVertices/PlaneBound.lean) holds for any $k\ge3$ affine widths over the nonnegative quadrant, including degenerate, redundant and empty cases. [`staircase_upper`](../lean/IvanovVertices/StaircaseUpper.lean) applies it to the staircase, and [`familyExact`](../lean/IvanovVertices/FamilyStaircase.lean) combines both bounds.

### Not an affine cube

An affine cube is symmetric about its centre $c$. In the untranslated coordinates the reflection $y\mapsto2c-y$ would map the body to itself. Reflecting the all-ones point gives $2c_t\ge1$. Reflecting $(0,b_1,0,\ldots,0)$ gives $2c_u\ge b_1$. Reflecting the origin gives the point $2c$, which must satisfy row 1 with a nonnegative $x_1$, so $2c_t+2c_u\le b_1$. These three inequalities are incompatible ([`notCube`](../lean/IvanovVertices/StaircaseUpper.lean)).

### Two proofs for dimensions eleven and twelve

`elevenWitness` and `twelveWitness` verify the table of base points for $k=9$ and $k=10$ by `decide`, which the kernel evaluates in integer arithmetic. `familyExact` proves the same facts symbolically for every $k\ge3$. The two routes share the geometric lemmas above.

## Products

Split $\mathbb R^{md}$ into $m$ blocks of $d$ coordinates and let each row of a primitive system act on one block. The intersection is the product of $m$ copies of the original body. The origin stays interior and the product stays bounded. After deleting one row of one block, keep the other blocks at the origin; the affected block then ranges over its row-deleted set, which is unbounded. Extreme points of a product are the products of extreme points, so the counts multiply.

The 33-dimensional staircase has $k=31$, 64 rows and $38\cdot2^{29}=19\cdot2^{30}$ extreme points, against $2^{33}=8\cdot2^{30}$ for the cube. Its $m$-fold product therefore has $(19/8)^m$ times the vertex count of the cube of dimension $33m$.

## What is formalized

### Checked by Lean

Every statement in the table above, for real linear functionals on `Fin d → ℝ`, with Mathlib's interior, boundedness, extreme points and affine equivalences. The [axiom report](verification/axioms.log) lists only `propext`, `Classical.choice` and `Quot.sound`. The sources contain no `sorry`, no `native_decide` and no added axiom.

### From halfspaces to the geometric statement

In the [frozen v1.0.0 release](https://doi.org/10.5281/zenodo.24637820), the passage from rows to facets was a paper argument. On the main branch, [`twelve_dictionary`](../lean/IvanovVertices/PolytopeFacets.lean) states the counterexample without mentioning a row list: a full-dimensional primitive polytope in real 12-space is the convex hull of precisely its 4,352 vertices and has 22 facets. Its facets are exactly its eleven-dimensional supporting-hyperplane faces. The boundary of each facet's supporting halfspace is the affine span of the facet, as in Ivanov's definition.

Here is why the 22 inequalities really count 22 different facets. Define a facet from the set alone, as a maximal nonempty proper convex face. If a proper face fitted in none of the row hyperplanes, it would have a point strictly satisfying each row, possibly a different point for each row. Averaging these witnesses inside the face makes every row strict at once. A face containing such a point must be the whole body: from that point one can continue the segment away from any other point of the body by a small positive distance. Thus every proper face lies in a row face. Conversely, each irredundant row admits a point tight on it and strictly inside all other rows. This both distinguishes the row faces and makes them maximal. [`FacetGeometry`](../lean/IvanovVertices/FacetGeometry.lean) proves the bijection, the uniqueness of the supporting halfspace, and that removing one facet gives exactly the intersection of the remaining rows. As a control, a segment defined by three rows, one repeated, still has just two facets.

For vertices, sum the functionals of the rows tight at a given extreme point. Equality at another feasible point would force equality on every tight row, allowing a short step in the opposite direction and contradicting extremality. Thus the extreme points are also the exposed singleton faces. The finite set of extreme points spans the full polytope by convex hull ([`PolytopeDictionary`](../lean/IvanovVertices/PolytopeDictionary.lean)). [`FacetExamples`](../lean/IvanovVertices/FacetExamples.lean) gives the intrinsic facet counts in dimension eleven and for the whole family from twelve onward. This is a formalization of the dictionary for these results; the historical identification with the classical facet-splitting construction below remains on paper.

### Not addressed

Dimensions 4 to 10, the weak inequality in dimension eleven, and any upper bound over all primitive polytopes.

## Prior work and attribution

### The conjecture

[Illya Ivanov, *Illuminating Primitive Polytopes*, arXiv:2607.08944v1](https://arxiv.org/abs/2607.08944v1), §1.4, Conjecture 6. The main result of that paper is Theorem 2 in §1.3, on illumination.

### Doubling every slack

[Yury Ustinovsky, *Doubling operation for polytopes and torus actions*, arXiv:0909.1050v1](https://arxiv.org/abs/0909.1050v1) (Russian Math. Surveys 64 (2009), no. 5), Definition 1, replaces each slack variable of a simple polytope of dimension $n$ with $m$ facets by a sum of two nonnegative variables. The result is a simple polytope of dimension $m+n$ with $2m$ facets. His Theorem 3 expresses its $h$-polynomial through that of the original; evaluated at $(1,1)$, the formula shows that the double has $2^{m-n}$ times as many vertices. A doubled polygon with $m$ edges thus has $m2^{m-2}$ vertices in dimension $m+2$, more than $2^{m+2}$ once $m\ge17$. Its standard realization is primitive by an elementary check that is not formalized here. The note concerns face numbers and torus actions and does not mention primitive polytopes.

### Splitting some of the slacks

[A. Bahri, M. Bendersky, F. R. Cohen and S. Gitler, arXiv:1011.0094v3](https://arxiv.org/abs/1011.0094v3), §2, Construction 2.2 and Theorem 2.4, assign to a simple polytope and a sequence $J$ of positive integers, one for each facet, a simple polytope $P(J)$. They attribute the underlying simplicial wedge to Provan and Billera. The proof of their Theorem 3.1 describes the vertices when one facet is split: a vertex on that facet yields one vertex, any other vertex yields two. Version 3 is titled *A new topological construction of infinite families of toric manifolds implying fan reduction*; later versions are titled *Operations on polyhedral products and a new topological construction of infinite families of toric manifolds*.

The staircase has the combinatorial type of $P(J)$ over a polygon with $k+2$ edges, where $J=(1,1,2,\ldots,2)$ and the two unsplit edges are adjacent. Theorem 2.4 then gives dimension $k+2$ and $2k+2$ facets, in agreement with the system above. This identification is a remark on paper. Those authors study toric manifolds; primitive polytopes do not appear in their paper.

### The incidence count

The modules `LineIncidence`, `PairCorners` and `IncidenceBudget` come from the six-dimensional package [conjecture-ivanov-vertex-bounds-6d v1.0.0](https://doi.org/10.5281/zenodo.24627133), where the same charging argument bounds primitive six-polytopes with ten facets. That package also cites the classical work of G. Blind and R. Blind on primitive polytopes with $2d-1$ and $2d-2$ facets. The [license audit](license-audit.md) lists the reused declarations.

### What this package adds

Integer coefficients for one realization in every dimension $d\ge5$, a Lean proof that the realization is primitive with the origin in its interior, the exact number of extreme points, the noncube test, and the product family. The construction itself is classical. Earlier observations of the same contradiction may exist under other names or unpublished; this package does not exclude them.
