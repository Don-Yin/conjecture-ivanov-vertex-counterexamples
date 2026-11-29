#!/usr/bin/env bash
# Rebuild one checkout of this repository on a fresh Linux machine and recheck it:
# pinned Lean and Mathlib, every module compiled here, the committed axiom report
# reproduced, every module replayed through the kernel, then the checks without Lean.
#   EXPECT_SHA=<commit> bash verify.sh <checkout>
set -euo pipefail
die() { echo "::error::$*" >&2; exit 1; }
subject=$(cd "$1" && pwd)
work=$(mktemp -d "${RUNNER_TEMP:-/tmp}/verify.XXXXXX")

[ "$(git -C "$subject" rev-parse HEAD)" = "${EXPECT_SHA:?}" ] || die "the checkout is not at $EXPECT_SHA"
[ -z "$(git -C "$subject" status --porcelain --ignored)" ] || die "the checkout is not pristine"

# The run writes about 12 GiB. Only GitHub's own disposable Ubuntu image may make room,
# by deleting two preinstalled SDKs it never uses; any other machine stops here.
need=13000
free() { df -Pm "$work" | awk 'NR == 2 { print $4 }'; }
if [ "$(free)" -lt "$need" ]; then
  if [ "${GITHUB_ACTIONS:-}" = true ] && [ "${RUNNER_OS:-}" = Linux ] \
    && [ "${RUNNER_ENVIRONMENT:-}" = github-hosted ] && grep -qx 'ID=ubuntu' /etc/os-release; then
    sudo rm -rf /usr/local/lib/android /usr/share/dotnet
  fi
  [ "$(free)" -ge "$need" ] || die "$need MiB of free disk are needed, $(free) MiB are available"
fi

# Lean, from the release archive pinned by SHA-256.
case $(uname -m) in
  x86_64) archive=lean-4.33.1-linux sum=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235 ;;
  aarch64) archive=lean-4.33.1-linux_aarch64 sum=f7353a8b2a8741c84558523e450556f9a1c45e3cafcf54399ce68c6a24c55f07 ;;
  *) die "no pinned Lean archive for $(uname -m)" ;;
esac
[ "$(cat "$subject/lean/lean-toolchain")" = leanprover/lean4:v4.33.1 ] || die "lean/lean-toolchain is not Lean 4.33.1"
curl -fsSL --retry 5 --retry-all-errors -o "$work/lean.tar.zst" \
  "https://github.com/leanprover/lean4/releases/download/v4.33.1/$archive.tar.zst"
echo "$sum  $work/lean.tar.zst" | sha256sum -c -
mkdir "$work/lean"
tar --zstd -xf "$work/lean.tar.zst" -C "$work/lean" --strip-components=1
rm "$work/lean.tar.zst"
export PATH="$work/lean/bin:$PATH"
lean --version

# Mathlib and its dependencies at the commits fixed by the manifest. Their compiled
# files come from the public Mathlib cache, and none may be left to build.
cd "$subject/lean"
echo "df10c6f11a232a3b6f3ddd1be14434ff19c02d1e48c828986b8df06352137e54  lake-manifest.json" | sha256sum -c -
lake exe cache get
lake build --no-build Mathlib

# Every tracked module is compiled in this run, and nothing else is.
git ls-files '*.lean' | sed 's/\.lean$//; s|/|.|g' | LC_ALL=C sort > "$work/modules"
LEAN_NUM_THREADS=1 lake build 2>&1 | tee "$work/build.log"
sed -nE 's#^[^ ]+ \[[0-9]+/[0-9]+\] Built ([^ ]+).*#\1#p' "$work/build.log" | LC_ALL=C sort > "$work/built"
diff "$work/modules" "$work/built" || die "the modules compiled here are not exactly the tracked sources"

# The fresh axiom report is the committed one and names only the three standard axioms.
LEAN_NUM_THREADS=1 lake env lean IvanovVertices.lean > "$work/axioms.log"
diff ../docs/verification/axioms.log "$work/axioms.log" || die "the axiom report differs from docs/verification/axioms.log"
standard='(propext|Classical\.choice|Quot\.sound)'
if tr -s '\n ' ' ' < "$work/axioms.log" | grep -oE 'axioms: \[[^]]*\]' | grep -vxE "axioms: \[$standard(, $standard)*\]"; then
  die "the axiom report names an axiom other than propext, Classical.choice, Quot.sound"
fi

# The kernel accepts every module again.
# shellcheck disable=SC2046
LEAN_NUM_THREADS=1 lake env leanchecker -v $(cut -d. -f1 "$work/modules" | LC_ALL=C sort -u) > "$work/kernel.log"
sed 's/^replaying //' "$work/kernel.log" | LC_ALL=C sort > "$work/replayed"
diff "$work/modules" "$work/replayed" || die "the kernel replay did not cover exactly the tracked sources"
sed 's/^replaying //' ../docs/verification/kernel-replay.log | LC_ALL=C sort | diff - "$work/replayed" \
  || die "the replayed modules differ from docs/verification/kernel-replay.log"

# Checks that do not use Lean.
cd "$subject"
# The sources are the ones the receipts were produced from, and all of them are listed.
sha256sum -c docs/verification/sources.sha256
cut -c67- docs/verification/sources.sha256 | LC_ALL=C sort > "$work/listed"
git ls-files lean | LC_ALL=C sort | diff "$work/listed" - \
  || die "docs/verification/sources.sha256 does not list exactly the tracked files under lean/"
# No construct that bypasses the kernel or adds an assumption. The scan passes only
# with grep status 1: every source was read and no line was selected.
scan=0
# shellcheck disable=SC2046
grep -nEw 'sorry|admit|native_decide|axiom|unsafe|opaque|partial|implemented_by|extern|reduceBool|ofReduceBool' \
  $(git ls-files 'lean/*.lean') || scan=$?
[ "$scan" -eq 1 ] || die "the source scan selected a line or failed (grep status $scan)"
# Added after v1.0.0: exact facet counts in dimensions eleven and twelve.
if [ -f scripts/check-facets.py ]; then
  PYTHONDONTWRITEBYTECODE=1 python3 scripts/check-facets.py | cmp - docs/verification/facet-counts.json
fi

[ -z "$(git -C "$subject" status --porcelain)" ] || die "the run changed tracked files"
echo "verified $EXPECT_SHA"
