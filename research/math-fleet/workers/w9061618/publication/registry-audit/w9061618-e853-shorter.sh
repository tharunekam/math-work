#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 OMA_CHECK_GIT_SOURCE=1 PYTHONUTF8=1
root=$PWD
out=$root/result
formal=$root/formal
canonical=$root/canonical
mkdir -p "$out"
cd "$canonical"
test "$(git rev-parse HEAD)" = "$CANDIDATE"
test "$(git rev-parse HEAD^)" = "$BASE"
test "$(git rev-parse HEAD^{tree})" = "$EXPECTED_TREE"
test -z "$(git status --porcelain)"
path='proofs/Erdos853.erdos_853.parts.i.R1.H1.lean'
test "$(git rev-parse "$CANDIDATE:$path")" = 27b7f875ab6db506a20a7006bb76c75d500cef1f
test "$(git rev-parse "$BASE:$path")" = ae6e4dfc48286d6d7421e2fe294d89fc51584ca2
test "$(git rev-parse "$BASE:reductions/Erdos853.erdos_853.parts.i.R1.lean")" = 8b823f455150d7456cd66959040c6ab4e136b373
test "$(git rev-parse "$BASE:tools/prooflen.py")" = 989a33b2cd9cbda33b76a0ce6d33d7b39129a264
git diff --no-renames --name-status "$BASE" HEAD > "$out/diff.txt"
test "$(cat "$out/diff.txt")" = "$(printf 'M\t%s' "$path")"
git show "$BASE:$path" > "$out/incumbent.lean"
echo '219ad9299da294e6cf0b10a5da5fc59bd1d54ce46e0ef441bc1be4a638b9ec05  proofs/Erdos853.erdos_853.parts.i.R1.H1.lean' | sha256sum -c -
python -I tools/prooflen.py "$out/incumbent.lean" "$path" | tee "$out/length.txt"
grep -Fx 'shorter 1155 1578' "$out/length.txt"
git rev-parse HEAD HEAD^ HEAD^{tree} > "$out/commits.txt"
git checkout -q --detach "$BASE"
git show "$CANDIDATE:$path" > "$path"
cd "$formal"
test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "$MATHLIB"
lean --version >"$out/lean-version.txt"
grep -F "$LEAN_REV" "$out/lean-version.txt"
python3 -I - <<'PY'
from pathlib import Path
p=Path("lakefile.toml")
text=p.read_text()
with p.open("a") as f:
    for lib in ("OMAStatements","OMAReductions"):
        Path(lib).mkdir(exist_ok=True)
        if f'name = "{lib}"' not in text:
            f.write(f'\n[[lean_lib]]\nname = "{lib}"\nglobs = ["{lib}.+"]\n')
            f.write('leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
PY

cd "$formal"
module=OMAReductions.R_Erdos853_erdos_853_parts_i_R1
lean --run "$canonical/tools/oma_stage.lean" "$canonical" "$module" --git > "$out/ancestor-stage.log" 2>&1
lake build "$module" > "$out/ancestor-build.log" 2>&1
cd "$canonical"
printf 'OMA_CHECK_GIT_SOURCE=1 OMA_FC=%q bash tools/check.sh %q %q\n' "$formal" "$path" "$out/verdict.json" | tee "$out/command.txt"
rc=0
OMA_FC="$formal" bash tools/check.sh "$path" "$out/verdict.json" >"$out/stdout" 2>"$out/stderr" || rc=$?
echo "$rc" >"$out/exit"
cat "$out/stdout" "$out/stderr"
test "$rc" = 0
cat "$out/verdict.json"
python -I -c 'import json,sys; j=json.load(open(sys.argv[1])); assert j["ok"] and j["verdict"]=="accepted" and not j["errors"] and j["theorem"]=="OMA.solution" and j["file"]==sys.argv[2] and j["target"]=="OMA.R_Erdos853_erdos_853_parts_i_R1.H1" and "sorryAx" not in j["log"], j' "$out/verdict.json" "$path"
python -I - "$out/verdict.json" <<'PY'
import json
import re
import sys
from pathlib import Path

verdict = json.loads(Path(sys.argv[1]).read_bytes())
EXPECTED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
audit = re.findall(r"^'OMA[.]solution' depends on axioms: \[([^\]]*)\]$", verdict["log"], re.MULTILINE)
assert len(audit) == 1, audit
assert set(audit[0].split(", ")) == EXPECTED_AXIOMS, audit
assert verdict["needsReduction"] == "Erdos853.erdos_853.parts.i.R1"
assert verdict["prerequisite"] == "reductions/Erdos853.erdos_853.parts.i.R1.lean"
assert verdict["polarity"] == "proof" and verdict["type"] == "step"
print("Exact signature, required reduction and all three audited axioms confirmed.")
PY
