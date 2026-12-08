#!/usr/bin/env bash
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$here/results" "$here/objects"
cd "$here/lean"
export LEAN_PATH="$here/objects"
lean --version | tee "$here/results/version.txt"
grep -F 'version 4.33.1' "$here/results/version.txt" >/dev/null
git rev-parse HEAD > "$here/results/commit.txt"
printf 'cd %q\nexport LEAN_PATH=%q\n' "$here/lean" "$here/objects" > "$here/results/commands.txt"

for name in WeightedCover Spec157 Profile_*; do
  module="${name%.lean}"
  printf 'lean -o ../objects/%s.olean %s.lean\n' "$module" "$module" >> "$here/results/commands.txt"
  lean -o "../objects/$module.olean" "$module.lean" > "$here/results/$module.log" 2>&1
  cat "$here/results/$module.log"
done

python3 - "$here" <<'PY'
import json
from pathlib import Path
import re
import sys

base = Path(sys.argv[1])
contract = json.loads((base / "kernel-contract.json").read_text())
results = {}
for name, expected in contract["proof_modules"].items():
    log = (base / "results" / (name + ".log")).read_text()
    if re.search(r"\b(?:sorryAx|compilerTrust|Lean\.ofReduceBool)\b|^.*\bwarning:", log, re.MULTILINE):
        raise SystemExit(f"unapproved declaration or warning in {name}")
    report = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*", log.strip())
    if not report or report.group(1) != expected:
        raise SystemExit(f"missing exact root audit for {name}: {log}")
    axioms = [value.strip() for value in (report.group(2) or "").split(",") if value.strip()]
    if not set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"unexpected axioms in {name}: {axioms}")
    results[name] = {"theorem": expected, "axioms": axioms, "exit_code": 0}
(base / "results" / "roots.json").write_text(json.dumps(results, indent=2) + "\n")
print(f"Verified {len(results)} source profiles")
PY
