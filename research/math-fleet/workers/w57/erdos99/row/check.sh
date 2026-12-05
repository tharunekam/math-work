#!/usr/bin/env bash
set -euo pipefail
out="$GITHUB_WORKSPACE/results"
source_dir="$GITHUB_WORKSPACE/evidence/$SOURCE"
prior="$GITHUB_WORKSPACE/prior"
work="$RUNNER_TEMP/w57-row"
mkdir -p "$out" "$work/SkeletonChain"
exec > >(tee "$out/row-check.log") 2>&1
set -x
test "$(git -C "$prior" rev-parse HEAD)" = "$PRIOR"
test "$(git -C "$GITHUB_WORKSPACE/evidence" rev-parse HEAD)" = "$GITHUB_SHA"
python3 "$source_dir/row/w57_localize_rows.py" --prior "$prior" --output "$source_dir/row/W57LocalizedRows.lean" --check
lake env python3 -c 'import os; print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep)))' > "$out/lake-lean-path.txt"
export LEAN_PATH="$work:$(cat "$out/lake-lean-path.txt")"
cd "$work"
for module in Interface ContactMinimal StrictStress SkeletonRelease SkeletonEHyp SkeletonSecondOrderA SkeletonSecondOrderB SkeletonGlue PointwiseStress SkeletonMain; do
  cp "$prior/SRC/SkeletonChain/$module.lean" "SkeletonChain/$module.lean"
  sha256sum "SkeletonChain/$module.lean" >> "$out/prior-sources.sha256"
  lean --root=. -o "SkeletonChain/$module.olean" "SkeletonChain/$module.lean"
  leanchecker "SkeletonChain.$module"
done
cp "$source_dir/lean/W57Active.lean" W57Active.lean
cp "$source_dir/row/W57LocalizedRows.lean" W57LocalizedRows.lean
cp "$source_dir/lean/W57GraphBall.lean" W57GraphBall.lean
cp "$source_dir/row/W57DegreeRows.lean" W57DegreeRows.lean
cp "$source_dir/row/W57DegreeCore.lean" W57DegreeCore.lean
for module in W57Active W57LocalizedRows W57GraphBall W57DegreeRows W57DegreeCore; do
  cp "$module.lean" "$out/"
  lean --root=. -o "$module.olean" "$module.lean"
  leanchecker "$module"
  sed "s/HELPER_MODULE/$module/g" "$source_dir/row/AxiomAudit.template" > "${module}Audit.lean"
  cp "${module}Audit.lean" "$out/"
  lean --root=. "${module}Audit.lean"
  sha256sum "$module.lean" >> "$out/sources.sha256"
done
python3 - "$out" <<'PYTHON'
import json
import os
import sys
from pathlib import Path
out = Path(sys.argv[1])
sources = {name: value for value, name in (line.split() for line in (out / "sources.sha256").read_text().splitlines())}
receipt = {
    "scope": "Hereditary row count for a dominated triangle-free Erdős 99 optimizer",
    "theorem": "W57.LocalRows.exists_dominated_row_count",
    "degree_three_theorem": "W57.DegreeRows.diameter_le_twice_chords_add_three",
    "degree_core_theorem": "W57.DegreeRows.exists_connected_core_with_diameter_count",
    "status": "passed", "exit_code": 0, "evidence_commit": os.environ["GITHUB_SHA"],
    "run_id": os.environ["GITHUB_RUN_ID"], "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "formal_commit": os.environ["FORMAL"], "mathlib_commit": os.environ["MATHLIB"],
    "prior_commit": os.environ["PRIOR"], "lean_version": (out / "lean-version.txt").read_text().strip(),
    "source_sha256": sources, "axiom_allowlist": ["propext", "Classical.choice", "Quot.sound"]
}
(out / "row-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt))
PYTHON
