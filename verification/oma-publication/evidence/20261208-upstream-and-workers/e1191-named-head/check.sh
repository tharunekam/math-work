#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH" LC_ALL=C.UTF-8 PYTHONUTF8=1
test "$(command -v timeout)" = /usr/bin/timeout
test "$(python3 -I -c 'import os; print(os.name)')" = posix
formal="$PWD/formal"
result="$PWD/$2"
mkdir -p "$result"
cd "$1"
test -z "$(git status --porcelain)"
git rev-parse HEAD > "$result/checked-commit.txt"
lean --version > "$result/lean-version.txt"
grep -F "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" "$result/lean-version.txt"
id=Erdos1191.erdos_1191.parts.i.R2.H1.R3.H1.R1
for file in "reductions/$id.lean" "proofs/$id.H1.lean"; do
  output="$result/${file%%/*}"
  mkdir -p "$output"
  sha256sum "$file" > "$output/source.sha256"
  printf 'OMA_FC=%q BASH_XTRACEFD=3 bash -x tools/check.sh %q %q 3>%q >%q 2>%q\n' "$formal" "$file" "$output/verdict.json" "$output/stock-full.trace" "$output/stdout" "$output/stderr" > "$output/command.txt"
  rc=0
  OMA_FC="$formal" BASH_XTRACEFD=3 bash -x tools/check.sh "$file" "$output/verdict.json" 3>"$output/stock-full.trace" >"$output/stdout" 2>"$output/stderr" || rc=$?
  printf '%d\n' "$rc" > "$output/exit-code.txt"
  cat "$output/stdout" "$output/stderr"
  if test -s "$output/verdict.json"; then cat "$output/verdict.json"; fi
  if test "$rc" -ne 0; then exit "$rc"; fi
  python3 -I - "$output/verdict.json" "$file" <<'PY'
import json, re, sys
v = json.load(open(sys.argv[1], encoding="utf-8"))
assert v["ok"] and v["verdict"] == "accepted" and not v["errors"] and v["file"] == sys.argv[2], v
module = "OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1"
expected = ("step", "OMA.solution", module + ".H1") if v["file"].startswith("proofs/") else (
    "reduction", module + ".main", "OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3.H1")
assert (v["type"], v["theorem"], v["target"]) == expected, v
audit = re.split(r"^OMA_AUDIT_[a-f0-9]+$", v.get("log", ""), flags=re.MULTILINE)[-1].strip()
pattern = "'" + re.escape(expected[1]) + r"' depends on axioms: \[([^\]]*)\]"
hits = re.findall(pattern, audit)
if hits:
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    assert len(hits) == 1 and {a.strip() for a in hits[0].split(",") if a.strip()} <= allowed, audit
else:
    assert "'" + expected[1] + "' does not depend on any axioms" in audit, audit
PY
done
test -z "$(git status --porcelain)"
