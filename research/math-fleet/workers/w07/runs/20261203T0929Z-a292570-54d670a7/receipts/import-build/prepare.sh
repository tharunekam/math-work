#!/usr/bin/env bash
# Materialize and build only the A292570 R1 imports at the pinned official Git tree.
set -euo pipefail
r=$(cd "$(dirname "$0")/.." && pwd -P)
peer=/workspace/scratch/993f2fea07fd/lean-env
module=OMAReductions.R_oeis_a292570_R1
export PATH="$peer/lean-4.33.1-linux/bin:$PATH"
export MATHLIB_NO_CACHE_ON_UPDATE=1 GIT_OPTIONAL_LOCKS=0 GIT_TERMINAL_PROMPT=0
export XDG_CACHE_HOME=/tmp MATHLIB_CACHE_DIR=/tmp/mathlib
exec 9<"$peer/runtime.lock"
date -u '+queued %FT%TZ'
flock --exclusive --timeout 1800 --conflict-exit-code 75 9
date -u '+acquired canonical exclusive lock %FT%TZ'
bwrap --ro-bind / / --bind "$r/formal" "$r/formal" --bind "$r/checker" "$r/checker" --dev /dev --proc /proc --tmpfs /tmp --chdir "$r/formal" -- bash -e -u -o pipefail -c '
  root=$1
  entry=$2
  test "$(git -C "$root/checker" rev-parse HEAD)" = a863f1f4d19cd28d108a7c9d19934c556da2caff
  test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
  test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
  test "$(git hash-object "$root/checker/tools/oma_stage.lean")" = "$(git -C "$root/checker" rev-parse HEAD:tools/oma_stage.lean)"
  git -C "$root/checker" --literal-pathspecs restore --source=HEAD --ignore-skip-worktree-bits --worktree -- statements/oeis-a292570.lean reductions/oeis-a292570.R1.lean
  test "$(git hash-object "$root/checker/statements/oeis-a292570.lean")" = e1837d2a2bb534af8a806c5914de81e70b91823f
  test "$(git hash-object "$root/checker/reductions/oeis-a292570.R1.lean")" = 5d225c5b30b11e79ee6a1dfec9b54d2ed47b0177
  lean --version
  lake --version
  date -u "+starting unmodified oma_stage --git %FT%TZ"
  timeout 60 lean --run "$root/checker/tools/oma_stage.lean" "$root/checker" "$entry" --git
  test "$(git hash-object OMAStatements/S_oeis_a292570.lean)" = e1837d2a2bb534af8a806c5914de81e70b91823f
  test "$(git hash-object OMAReductions/R_oeis_a292570_R1.lean)" = 5d225c5b30b11e79ee6a1dfec9b54d2ed47b0177
  sha256sum OMAStatements/S_oeis_a292570.lean OMAReductions/R_oeis_a292570_R1.lean
  date -u "+starting lake build $entry %FT%TZ"
  timeout 1200 lake build "$entry"
  date -u "+completed lake build $entry %FT%TZ"
  for leaf in OMAStatements/S_oeis_a292570 OMAReductions/R_oeis_a292570_R1; do
    test -s ".lake/build/lib/lean/$leaf.trace"
    test -s ".lake/build/lib/lean/$leaf.olean"
    sha256sum ".lake/build/lib/lean/$leaf.olean" ".lake/build/lib/lean/$leaf.trace"
  done' bash "$r" "$module"
