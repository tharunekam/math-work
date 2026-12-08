#!/usr/bin/env bash
# Reuse a runner-owned, previously populated FormalConjectures checkout.
# Usage: bash replay-clean-fork.sh CLEAN_FORK PRIVATE_FORMAL_CHECKOUT NEW_RECEIPT_DIRECTORY
set -euo pipefail

fork_root=$(cd "${1:?clean fork path required}" && pwd -P)
formal_root=$(cd "${2:?private cached FormalConjectures checkout required}" && pwd -P)
receipt_path=${3:?new receipt directory required}
mkdir "$receipt_path"
receipt=$(cd "$receipt_path" && pwd -P)
target=proofs/oeis-a075788.R1.H3.R1.H2.lean
head=06d8519f8e7cfc073866048cd0bcf9d9e9a724b2
base=c14030243e7c064da8da7bd2d7840b7dacf90f94
source_hash=7b484da9548b4d3a921bc58b9710eaa4bcb5a55893deeff8e5f770eb0659d04f

cd "$fork_root"
test "$(git rev-parse HEAD)" = "$head"
test "$(git rev-parse HEAD^)" = "$base"
git diff-tree --no-commit-id --name-status -r HEAD >"$receipt/diff.tsv"
test "$(cat "$receipt/diff.tsv")" = "$(printf 'A\t%s' "$target")"
test "$(git hash-object "$target")" = 349c3a6e06fb6adca20d0a4753ac00104240dd35
test -z "$(git status --porcelain --untracked-files=no)"
test "$(git -C "$formal_root" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$formal_root/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
lean --version | tee "$receipt/lean-version.txt"
grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 "$receipt/lean-version.txt"
printf '%s  %s\n' "$source_hash" "$target" | sha256sum -c -
sha256sum "$target" tools/check.sh tools/lint.py tools/oma_stage.lean tools/oma_audit.lean \
  data/catalog.json statements/oeis-a075788.lean reductions/oeis-a075788.R1.lean \
  reductions/oeis-a075788.R1.H3.R1.lean >"$receipt/inputs.sha256"
printf '%s\n' "$head" >"$receipt/fork-commit"
printf '%s\n' "$base" >"$receipt/upstream-base"
printf 'OMA_FC=%q bash tools/check.sh %q %q\n' "$formal_root" "$target" "$receipt/verdict.json" >"$receipt/command.txt"

# The stock workstation path reuses the existing Mathlib and native build.
# Selecting it avoids copying the entire cached build into a second checkout.
export OMA_FC="$formal_root"
unset OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES
date -u +%FT%TZ >"$receipt/started-at.txt"
rc=0
bash tools/check.sh "$target" "$receipt/verdict.json" >"$receipt/check.stdout" 2>"$receipt/check.stderr" || rc=$?
date -u +%FT%TZ >"$receipt/finished-at.txt"
printf '%s\n' "$rc" >"$receipt/exit-status.txt"
cat "$receipt/check.stdout" "$receipt/check.stderr"
if [ -f "$receipt/verdict.json" ]; then cat "$receipt/verdict.json"; fi
if [ "$rc" -ne 0 ]; then exit "$rc"; fi
python3 -I - "$receipt/verdict.json" <<'PY'
import json
import re
import sys

with open(sys.argv[1], encoding="utf-8") as handle:
    verdict = json.load(handle)
assert verdict["ok"] and verdict["verdict"] == "accepted" and verdict["errors"] == []
assert verdict["theorem"] == "OMA.solution" and verdict["target"] == "OMA.R_oeis_a075788_R1_H3_R1.H2"
audit = re.search(r"'OMA\.solution' depends on axioms: \[([^\]]*)\]", verdict["log"])
assert audit and set(map(str.strip, audit[1].split(","))) == {"propext", "Classical.choice", "Quot.sound"}
PY
