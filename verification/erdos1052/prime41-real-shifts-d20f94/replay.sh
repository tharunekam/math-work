#!/usr/bin/env bash
# Usage: bash replay.sh EVIDENCE_CHECKOUT MATHLIB_CHECKOUT EMPTY_BUILD_DIR RECEIPT_DIR
set -euo pipefail
if [[ $# != 4 ]]; then
  echo "Usage: $0 EVIDENCE_CHECKOUT MATHLIB_CHECKOUT EMPTY_BUILD_DIR RECEIPT_DIR" >&2
  exit 2
fi
evidence=$(realpath "$1")
mathlib=$(realpath "$2")
mkdir -p "$3" "$4"
build=$(realpath "$3")
receipt=$(realpath "$4")
if [[ -n "$(ls -A "$build")" ]]; then
  echo "The build directory must be empty so stale objects cannot satisfy an import." >&2
  exit 2
fi
trap 'rc=$?; printf "%d\n" "$rc" >"$receipt/exit-code"; exit "$rc"' EXIT

mathlib_pin=0df444a360eaa60ab8c11dca51a86af692955474
lean_pin=819816b2e0a3bf405af45ae5c7af2491d8f5bee6
test "$(git -C "$mathlib" rev-parse HEAD)" = "$mathlib_pin"
test "$(cat "$mathlib/lean-toolchain")" = leanprover/lean4:v4.33.1
lean --version | tee "$receipt/lean-version.txt"
grep -F "version 4.33.1, x86_64-unknown-linux-gnu, commit $lean_pin, Release" "$receipt/lean-version.txt"
lake --version | tee "$receipt/lake-version.txt"
git -C "$evidence" rev-parse HEAD >"$receipt/evidence-commit.txt"
git -C "$mathlib" rev-parse HEAD >"$receipt/mathlib-commit.txt"
sha256sum "$mathlib/lake-manifest.json" >"$receipt/mathlib-manifest.sha256"

modules=(CertifiedLogRotation Prime41LogEnclosuresPowers Prime41LogEnclosuresEndpoints
         Prime41LogEnclosuresIntegerRotation Prime41LogEnclosuresRealShift)
: >"$receipt/sources.git-blobs"
: >"$receipt/sources.sha256"
for module in "${modules[@]}"; do
  path="lemmas/$module.lean"
  blob=$(git -C "$evidence" rev-parse "HEAD:$path")
  test "$(git -C "$evidence" hash-object "$path")" = "$blob"
  printf '%s  %s\n' "$blob" "$path" >>"$receipt/sources.git-blobs"
  cp "$evidence/$path" "$build/$module.lean"
  (cd "$build" && sha256sum "$module.lean") >>"$receipt/sources.sha256"
done
lake_path=$(cd "$mathlib" && lake env printenv LEAN_PATH)
absolute_paths=$(python3 -I - "$mathlib" "$lake_path" <<'PY'
import os
import sys

root, search_path = sys.argv[1:]
print(os.pathsep.join(os.path.abspath(os.path.join(root, p)) for p in search_path.split(os.pathsep) if p))
PY
)
export LEAN_PATH="$build:$absolute_paths"
cd "$build"
: >"$receipt/objects.sha256"
: >"$receipt/axiom-names.txt"
for module in "${modules[@]}"; do
  echo "Compiling $module"
  lean -j1 -DwarningAsError=true --root="$build" -o "$module.olean" "$module.lean" 2>&1 |
    tee "$receipt/$module.compile.log"
  test -s "$module.olean"
  sha256sum "$module.olean" >>"$receipt/objects.sha256"
done

# Read all five newly built modules in the audit.
{
  for module in "${modules[@]}"; do printf 'import %s\n' "$module"; done
  printf '\nset_option format.width 1200\n'
  prefix=Erdos1052.Prime41LogEnclosures
  for name in real_euler_one_of_integer real_euler_five_of_integer first_real_hit_one first_real_hit_five least_real_euler_one least_real_euler_five; do
    printf '#print axioms %s.%s\n' "$prefix" "$name"
    printf '%s.%s\n' "$prefix" "$name" >>"$receipt/axiom-names.txt"
  done
} >Prime41ReplayAudit.lean
cp Prime41ReplayAudit.lean "$receipt/"
lean -j1 -DwarningAsError=true --root="$build" Prime41ReplayAudit.lean 2>&1 |
  tee "$receipt/named-axioms.log"
python3 -I - "$receipt" <<'PY'
import pathlib
import re
import sys

receipt = pathlib.Path(sys.argv[1])
expected = (receipt / "axiom-names.txt").read_text().splitlines()
lines = (receipt / "named-axioms.log").read_text().splitlines()
if len(expected) != 6 or len(set(expected)) != 6 or len(lines) != len(expected):
    raise SystemExit(f"Expected 6 distinct named reports, got {len(expected)} names and {len(lines)} output lines")
pattern = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])")
allowed = {"propext", "Quot.sound", "Classical.choice"}
for name, line in zip(expected, lines):
    match = pattern.fullmatch(line)
    if not match or match[1] != name:
        raise SystemExit(f"Missing or malformed axiom report for {name}: {line}")
    axioms = set(match[2].split(", ")) if match[2] else set()
    if not axioms <= allowed:
        raise SystemExit(f"Unexpected axioms for {name}: {sorted(axioms - allowed)}")
print(f"Verified exactly {len(lines)} axiom reports by declaration name.")
PY

for module in "${modules[@]}"; do
  echo "Replaying $module with leanchecker"
  leanchecker "$module" 2>&1 | tee "$receipt/$module.leanchecker.log"
done
printf 'All %d source modules compiled and replayed.\n' "${#modules[@]}" | tee "$receipt/result.txt"
