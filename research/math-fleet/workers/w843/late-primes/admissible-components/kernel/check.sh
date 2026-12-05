#!/usr/bin/env bash
set -euo pipefail

source_dir=$(cd "$(dirname "$0")" && pwd)
result_dir=${RUNNER_TEMP:-/tmp}/w843-components-${GITHUB_RUN_ID:-local}-${GITHUB_JOB:-check}
mkdir -p "$result_dir"
cd "$result_dir"
cp "$source_dir/Component.lean" .
export LEAN_PATH="$result_dir"
toolchain=leanprover/lean4:v4.33.1
compiler=(elan run "$toolchain" lean)
"${compiler[@]}" --version | tee version.txt
rg -q '4\.33\.1.*819816b2e0a3' version.txt
git -C "$source_dir" rev-parse HEAD | tee source-commit.txt
git -C "$source_dir" hash-object "$source_dir/Component.lean" | tee core-blob.txt
python3 - "$source_dir/manifest.json" <<'PY'
import json, pathlib, sys
data = json.loads(pathlib.Path(sys.argv[1]).read_text())
assert pathlib.Path("core-blob.txt").read_text().strip() == data["core_blob"]
PY
"${compiler[@]}" -DwarningAsError=true -o Component.olean Component.lean 2>&1 | tee core.log
for gap in "$@"; do
  node "$source_dir/export.mjs" "$gap" "$result_dir" | tee "Case$gap.json"
  { /usr/bin/time -v "${compiler[@]}" -DwarningAsError=true "Case$gap.lean"; } 2>&1 | tee "Case$gap.log"
  python3 - "$gap" <<'PY'
import pathlib, re, sys

gap = sys.argv[1]
files = ["Component", "Case" + gap]
blocked = re.compile(r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for stem in files:
    source = pathlib.Path(stem + ".lean").read_text()
    if blocked.search(source):
        raise ValueError("disallowed source token in " + stem)
    log_name = "core.log" if stem == "Component" else stem+".log"
    log = pathlib.Path(log_name).read_text()
    for names in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log):
        actual = {name.strip() for name in names.split(",") if name.strip()}
        if actual - allowed:
            raise ValueError("unexpected kernel axiom: " + str(actual - allowed))
    if stem != "Component":
        for theorem in ["upper_in_normalized_period","upper","attainable"]:
            if not re.search(r"Case"+gap+r"\."+theorem+r"' (?:depends on|does not depend on)", log):
                raise ValueError("missing kernel theorem receipt " + theorem)
PY
  echo "Case$gap exit=0" | tee -a accepted.txt
done
