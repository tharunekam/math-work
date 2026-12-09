#!/usr/bin/env bash
set -euo pipefail
out="$GITHUB_WORKSPACE/results"
source_dir="$GITHUB_WORKSPACE/evidence/$SOURCE"
prior="$GITHUB_WORKSPACE/prior"
work="$RUNNER_TEMP/w57-free-family"
mkdir -p "$out" "$work"
exec > >(tee "$out/family-check.log") 2>&1
set -x
test "$(git -C "$prior" rev-parse HEAD)" = "$PRIOR"
test "$(git -C "$GITHUB_WORKSPACE/evidence" rev-parse HEAD)" = "$GITHUB_SHA"
printf '%s  %s\n' 7d08a62b386703402ddcb543812589ef0195a9272b1764fa71f4b07e07e852bd "$source_dir/prerequisites/Erdos99.erdos_99.R2.lean" | sha256sum --strict --check
python3 "$source_dir/family/compile_order.py" "$source_dir" "$prior" > "$out/compile-order.tsv"
lake env python3 -c 'import os; print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep)))' > "$out/lake-lean-path.txt"
export LEAN_PATH="$work:$(cat "$out/lake-lean-path.txt")"
cd "$work"
while IFS=$'\t' read -r module source; do
  target="${module//.//}"
  mkdir -p "$(dirname "$target")"
  cp "$source" "$target.lean"
  if [[ "$module" == W57* ]]; then
    cp "$source" "$out/"
  fi
  lean --root=. -o "$target.olean" "$target.lean"
  leanchecker "$module"
  sha256sum "$target.lean" >> "$out/sources.sha256"
  if [[ "$module" == W57* ]]; then
    sed "s/HELPER_MODULE/$module/g" "$source_dir/row/AxiomAudit.template" > "${module}Audit.lean"
    cp "${module}Audit.lean" "$out/"
    lean --root=. "${module}Audit.lean"
  fi
done < "$out/compile-order.tsv"
python3 - "$out" <<'PYTHON'
import json, os, sys
from pathlib import Path
out = Path(sys.argv[1])
receipt = {
    "scope": "Independent free sites and isometry classes of triangle-free global minimizers",
    "theorem": "W57.FreeFamily.target_iff_eventually_finite_classes",
    "status": "passed", "exit_code": 0, "evidence_commit": os.environ["GITHUB_SHA"],
    "run_id": os.environ["GITHUB_RUN_ID"], "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "formal_commit": os.environ["FORMAL"], "mathlib_commit": os.environ["MATHLIB"],
    "prior_commit": os.environ["PRIOR"], "lean_version": (out / "lean-version.txt").read_text().strip(),
    "source_sha256": {name: h for h, name in (line.split() for line in (out / "sources.sha256").read_text().splitlines())},
    "axiom_allowlist": ["propext", "Classical.choice", "Quot.sound"]
}
(out / "family-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt))
PYTHON
