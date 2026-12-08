#!/usr/bin/env bash
set -euo pipefail
scope="$1"
lane="${2:-0}"
root="$GITHUB_WORKSPACE/evidence/research/math-fleet/workers/w50/runs/20261204-erdos132/incidence/real-metric-orders"
out="$GITHUB_WORKSPACE/stock"
mkdir -p "$out"
installer="$GITHUB_WORKSPACE/evidence/cleanup/issue84-divisor-density-proof-review/checker/elan-init.sh"
echo "a620ff1641616222c8d37c54845492004bb84d6877cdbc944dd65c1aa685bf53  $installer" | sha256sum -c
bash "$installer" -y --no-modify-path --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
cd "$GITHUB_WORKSPACE/formal"
test "$(cat lean-toolchain)" = leanprover/lean4:v4.33.1
git -C "$GITHUB_WORKSPACE/evidence" rev-parse HEAD | tee "$out/source-commit.txt"
git rev-parse HEAD | tee "$out/project-commit.txt"
lean --version | tee "$out/lean-version.txt"
lake exe cache get
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
export LEAN_PATH="$PWD:$(lake env printenv LEAN_PATH)"
check_module() {
  local source="$1" expected="$2" name
  name="$(basename "$source" .lean)"
  cp "$source" "$name.lean"
  sha256sum "$name.lean" | tee -a "$out/source-hashes.txt"
  echo "lean -o $name.olean $name.lean" | tee -a "$out/commands.txt"
  lean -o "$name.olean" "$name.lean" 2>&1 | tee "$out/$name.stdout"
  echo "$name exit 0" | tee -a "$out/exits.txt"
  python3 - "$name" "$expected" "$out" <<'PY'
import pathlib, re, sys
name, expected, out = sys.argv[1:]
src = pathlib.Path(name + ".lean").read_text()
log = pathlib.Path(out, name + ".stdout").read_text()
assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", src)
assert not re.search(r"\b(warning|error):", log, re.I), log
rows = [line for line in log.splitlines() if "axioms" in line]
assert len(rows) == int(expected), rows
for line in rows:
    if "does not depend on any axioms" in line:
        continue
    match = re.fullmatch(r".*depends on axioms: \[([^\]]*)\]", line)
    assert match and set(match[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"}, line
PY
}
check_module "$root/LiftCliqueCertificate.lean" 4
check_module "$root/FiveAdicRingCertificate.lean" 1
if [[ "$scope" == page ]]; then
  node "$root/five-adic-kernel/replay-ring-witnesses.mjs" | tee "$out/replay.json"
  for ((i=10*lane;i<10*lane+10;i++)); do
    name="$(printf 'BankColorPage%02d' "$i")"
    check_module "$root/five-adic-kernel/$name.lean" 1
    cp "$name.olean" "$out/"
  done
else
  for ((i=0;i<40;i++)); do
    name="$(printf 'BankColorPage%02d' "$i")"
    test -s "$GITHUB_WORKSPACE/pages/$name.olean"
    cp "$GITHUB_WORKSPACE/pages/$name.olean" .
  done
  check_module "$root/five-adic-kernel/BankColorAll.lean" 3
fi
