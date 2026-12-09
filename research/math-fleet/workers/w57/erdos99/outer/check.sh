#!/usr/bin/env bash
set -euo pipefail
out="$GITHUB_WORKSPACE/results"
source_dir="$GITHUB_WORKSPACE/evidence/$SOURCE"
prior="$GITHUB_WORKSPACE/prior"
upstream="$GITHUB_WORKSPACE/upstream"
work="$RUNNER_TEMP/w57-exterior"
mkdir -p "$out" "$work"
exec > >(tee "$out/exterior-check.log") 2>&1
set -x
test "$(git -C "$prior" rev-parse HEAD)" = "$PRIOR"
test "$(git -C "$upstream" rev-parse HEAD)" = "$UPSTREAM"
r2="$upstream/reductions/Erdos99.erdos_99.R2.lean"
test "$(git -C "$upstream" rev-parse HEAD:reductions/Erdos99.erdos_99.R2.lean)" = bd10bfd35a73fa84067a2b5a98cc4164dc0570df
printf '%s  %s\n' '7d08a62b386703402ddcb543812589ef0195a9272b1764fa71f4b07e07e852bd' "$r2" | sha256sum --strict --check
test "$(git -C "$GITHUB_WORKSPACE/evidence" rev-parse HEAD)" = "$GITHUB_SHA"
python3 "$source_dir/row/w57_localize_rows.py" --prior "$prior" --output "$source_dir/row/W57LocalizedRows.lean" --check
python3 "$source_dir/outer/compile_order.py" "$source_dir" "$prior" "$upstream" > "$out/compile-order.tsv"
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
  if ! lean --root=. -o "$target.olean" "$target.lean"; then
    if [[ "$module" == W57* ]]; then
      python3 - "$out" <<'DIAG'
from pathlib import Path
import sys
out = Path(sys.argv[1])
workers = [(name, Path(path)) for name, path in (line.split("\t") for line in (out / "compile-order.tsv").read_text().splitlines()) if name.startswith("W57")]
sources = {name: path.read_text().splitlines() for name, path in workers}
imports = sorted({line for lines in sources.values() for line in lines if line.startswith("import ") and line[7:] not in sources})
joined = list(imports)
labels = []
for name, lines in sources.items():
    labels.append(f"{name} line 1 is diagnostic line {len(joined) + 1}")
    joined.extend("" if line.startswith("import ") else line for line in lines)
(out / "diagnostic-offsets.txt").write_text("\n".join(labels) + "\n")
Path("ExteriorDiagnostics.lean").write_text("\n".join(joined) + "\n")
DIAG
      lean --root=. ExteriorDiagnostics.lean > "$out/exterior-diagnostics.log" 2>&1 || true
    fi
    exit 1
  fi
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
    "scope": "Original planar triangle-free minimizers and their internal diameter chords",
    "theorem": "W57.ChordCount.exists_connected_core_with_many_diameters",
    "status": "passed", "exit_code": 0, "evidence_commit": os.environ["GITHUB_SHA"],
    "run_id": os.environ["GITHUB_RUN_ID"], "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "formal_commit": os.environ["FORMAL"], "mathlib_commit": os.environ["MATHLIB"],
    "prior_commit": os.environ["PRIOR"], "lean_version": (out / "lean-version.txt").read_text().strip(),
    "source_sha256": {name: h for h, name in (line.split() for line in (out / "sources.sha256").read_text().splitlines())},
    "axiom_allowlist": ["propext", "Classical.choice", "Quot.sound"]
}
(out / "exterior-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt))
PYTHON
