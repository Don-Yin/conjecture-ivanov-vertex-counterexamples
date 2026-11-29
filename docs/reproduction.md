# Reproduce the Lean checks

Install [elan](https://github.com/leanprover/elan) and make `lake` available. [`lean-toolchain`](../lean/lean-toolchain) selects Lean 4.33.1. [`lake-manifest.json`](../lean/lake-manifest.json) pins Mathlib to commit `0df444a360eaa60ab8c11dca51a86af692955474` (tag `v4.33.1`) and fixes the revision of each of its dependencies. The first setup needs a network connection for the toolchain and the Mathlib cache. No private cache and no earlier build of this project is required.

Run from the repository root:

```sh
(cd lean && lake exe cache get && LEAN_NUM_THREADS=1 lake build)
(cd lean && LEAN_NUM_THREADS=1 lake env lean IvanovVertices.lean)
(cd lean && LEAN_NUM_THREADS=1 lake env leanchecker -v IvanovVertices)
```

## What each command shows

The first command builds the default target, the library `IvanovVertices`. Its root module imports all modules under [`lean/IvanovVertices/`](../lean/IvanovVertices), including the facets and finite-convex-hull proofs. The current branch extends the halfspace statements in [v1.0.0](https://doi.org/10.5281/zenodo.24637820). The [build receipt](verification/lean-build.log) uses cached dependencies and fresh project targets. It ends with `Build completed successfully`. Its linter warnings concern unused section variables in `LineIncidence` and do not affect any statement.

The second command prints the [axiom report](verification/axioms.log) for the original halfspace results, the supporting lemmas, and the new [geometric endpoint](../lean/IvanovVertices/PolytopeFacets.lean) `twelve_dictionary`. Each line must end with `[propext, Classical.choice, Quot.sound]`: propositional extensionality, classical choice and quotient soundness. A proof containing `sorry` would list `sorryAx`, and one using `native_decide` would list `Lean.ofReduceBool`. To compare a fresh report with the receipt and count the lines that name any other axiom:

```sh
(cd lean && LEAN_NUM_THREADS=1 lake env lean IvanovVertices.lean) | diff - docs/verification/axioms.log
grep -vc 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' docs/verification/axioms.log
```

The first command prints nothing when the reports agree. The second prints `0`.

The third command [replays the compiled declarations](verification/kernel-replay.log) of all sixteen modules against their imports. It uses Lean's kernel; it is not a second prover.

## Check the sources against the receipts

```sh
shasum -a 256 -c docs/verification/sources.sha256
grep -rnEw 'sorry|admit|native_decide|axiom|unsafe|opaque|partial|implemented_by|extern|reduceBool|ofReduceBool' \
  lean/IvanovVertices.lean lean/IvanovVertices
case $? in 0) echo "match found"; false ;; 1) echo "no match" ;; *) echo "scan failed"; false ;; esac
```

[`sources.sha256`](verification/sources.sha256) lists the Lean sources and the Lake configuration from which the receipts were produced. The `grep` searches the root module and every file under `lean/IvanovVertices` for constructs that would bypass the kernel or add assumptions, and the last line reads its exit status. The check passes only when it ends with `no match`: `grep` then read every source and selected no line (status 1). A selected line ends in `match found`, and a missing or unreadable source (status 2) ends in `scan failed`. The [recorded scan](verification/source-scan.log) is its output. [`environment.txt`](verification/environment.txt) records the tool versions, commands and exit codes of the local run.

## Independent count from the halfspaces

Run `python3 scripts/check-facets.py` with Python 3.10 or newer. The [checker](../scripts/check-facets.py) intersects pairs of boundary lines in the base plane in exact rational arithmetic, enumerates fibre corners and measures the affine rank of the vertices on each row hyperplane. Its [output](verification/facet-counts.json) gives 20 distinct facets of dimension 10 and 2,048 vertices in dimension eleven; it gives 22 distinct facets of dimension 11 and 4,352 vertices in dimension twelve. With the optional `--qhull` flag and `qhalf` on the path, it also checks that the complete vertex sets match a numerical halfspace intersection after rounding to the verified integer coordinates. Neither calculation is an assumption of the Lean theorem.

The [Linux workflow](../.github/workflows/verify.yml) checks the v1.0.0 tag and the current commit in separate fresh jobs. [Run history](https://github.com/Don-Yin/conjecture-ivanov-vertex-counterexamples/actions/workflows/verify.yml).

## Use from another Lake package

The Lake package is named `ivanovvertices` and its only library is `IvanovVertices`. Every declaration lives in the namespace `IvanovVertices`, the main theorems in `IvanovVertices.Staircase`. The six-dimensional package uses the package name `primitive6d` and the library `Primitive6D`, so both can be required and imported together.

Build products, dependency checkouts and caches are not distributed. Lean reads no external solver output, certificate file or generated data.
