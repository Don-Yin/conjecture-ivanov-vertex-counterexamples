# Reproduce the Lean checks

Install [elan](https://github.com/leanprover/elan) and make `lake` available. [`lean-toolchain`](../lean/lean-toolchain) selects Lean 4.33.1. [`lake-manifest.json`](../lean/lake-manifest.json) pins Mathlib to commit `0df444a360eaa60ab8c11dca51a86af692955474` (tag `v4.33.1`) and fixes the revision of each of its dependencies. The first setup needs a network connection for the toolchain and the Mathlib cache. No private cache and no earlier build of this project is required.

Run from the repository root:

```sh
(cd lean && lake exe cache get && LEAN_NUM_THREADS=1 lake build)
(cd lean && LEAN_NUM_THREADS=1 lake env lean IvanovVertices.lean)
(cd lean && LEAN_NUM_THREADS=1 lake env leanchecker -v IvanovVertices)
```

## What each command shows

The first command builds the default target, the library `IvanovVertices`. Its root module imports all eleven modules under [`lean/IvanovVertices/`](../lean/IvanovVertices), so a successful build covers every statement in the [proof notes](proof.md). The [build receipt](verification/lean-build.log) uses cached dependencies and fresh project targets. It ends with `Build completed successfully`. Its linter warnings concern unused section variables in `LineIncidence` and do not affect any statement.

The second command prints the [axiom report](verification/axioms.log) for the ten main theorems and ten supporting lemmas. Each line must end with `[propext, Classical.choice, Quot.sound]`: propositional extensionality, classical choice and quotient soundness. A proof containing `sorry` would list `sorryAx`, and one using `native_decide` would list `Lean.ofReduceBool`. To compare a fresh report with the receipt and count the lines that name any other axiom:

```sh
(cd lean && LEAN_NUM_THREADS=1 lake env lean IvanovVertices.lean) | diff - docs/verification/axioms.log
grep -vc 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' docs/verification/axioms.log
```

The first command prints nothing when the reports agree. The second prints `0`.

The third command [replays the compiled declarations](verification/kernel-replay.log) of all twelve modules against their imports. It uses Lean's kernel; it is not a second prover.

## Check the sources against the receipts

```sh
shasum -a 256 -c docs/verification/sources.sha256
grep -rnEw 'sorry|admit|native_decide|axiom|unsafe|opaque|partial|implemented_by|extern|reduceBool|ofReduceBool' \
  lean/IvanovVertices.lean lean/IvanovVertices
case $? in 0) echo "match found"; false ;; 1) echo "no match" ;; *) echo "scan failed"; false ;; esac
```

[`sources.sha256`](verification/sources.sha256) lists the Lean sources and the Lake configuration from which the receipts were produced. The `grep` searches the root module and every file under `lean/IvanovVertices` for constructs that would bypass the kernel or add assumptions, and the last line reads its exit status. The check passes only when it ends with `no match`: `grep` then read every source and selected no line (status 1). A selected line ends in `match found`, and a missing or unreadable source (status 2) ends in `scan failed`. The [recorded scan](verification/source-scan.log) is its output. [`environment.txt`](verification/environment.txt) records the tool versions, commands and exit codes of the local run.

## Use from another Lake package

The Lake package is named `ivanovvertices` and its only library is `IvanovVertices`. Every declaration lives in the namespace `IvanovVertices`, the main theorems in `IvanovVertices.Staircase`. The six-dimensional package uses the package name `primitive6d` and the library `Primitive6D`, so both can be required and imported together.

Build products, dependency checkouts and caches are not distributed. No external solver, certificate file or generated data is involved.
