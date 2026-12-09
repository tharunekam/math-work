#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH"
export LC_ALL=C.UTF-8 PYTHONUTF8=1

workspace=$PWD
canonical=$workspace/canonical
formal=$workspace/formal
result=$workspace/result
leaf=proofs/oeis-a239207.R1.H1.lean
module=OMAReductions.R_oeis_a239207_R1
mkdir -p "$result"
trap 'rc=$?; date -u +%FT%TZ > "$result/finished.txt"; printf "%d\n" "$rc" > "$result/driver-exit-code.txt"' EXIT
date -u +%FT%TZ > "$result/started.txt"
exec > >(tee "$result/driver.stdout.log") 2> >(tee "$result/driver.stderr.log" >&2)

test "$(command -v timeout)" = /usr/bin/timeout
test "$(python3 -I -c 'import os; print(os.name)')" = posix
cd "$canonical"
test "$(git rev-parse HEAD)" = 0bc24881caefbeef9b933eb0a1913f56cb5e0e0e
test "$(git rev-parse HEAD^)" = 19f804e659987da73a53ed655a53946113377b1a
git cat-file commit HEAD > "$result/fork-commit.txt"
git diff --no-renames --name-status HEAD^ HEAD > "$result/tree-delta.txt"
test "$(cat "$result/tree-delta.txt")" = "$(printf 'A\t%s' "$leaf")"
test -z "$(git status --porcelain)"

python3 -I - "$result" <<'PY'
import hashlib
import json
from pathlib import Path
import subprocess
import sys

expected = {
    "proofs/oeis-a239207.R1.H1.lean": "195b0c90930bb8f91595d93b74da47e9a2d97e18",
    "statements/oeis-a239207.lean": "94d48d4646fe8451a587035531cf02a47df68fc1",
    "reductions/oeis-a239207.R1.lean": "c80fb6eaa0f10c01cae425e43314bccfeac3a14d",
    "data/catalog.json": "9c9b1d20803851094031450fef9edfa7c1ff393a",
    "tools/check.sh": "811104a5e4640936c6756b6af84cebb84c13f9bc",
    "tools/lint.py": "1de1860775096b64aa201a05483e73a5b8309d61",
    "tools/oma_stage.lean": "e0e6064c6c70e6e184a9186571a4a4131bfc128b",
    "tools/oma_audit.lean": "9015b86e89b0de2725b18088f46a3bdc330b3a7b",
}
inputs = {}
for path, blob in expected.items():
    data = Path(path).read_bytes()
    assert hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == blob, path
    assert subprocess.check_output(["git", "rev-parse", "HEAD:" + path], text=True).strip() == blob, path
    inputs[path] = {"git_blob": blob, "sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data)}
proof = inputs["proofs/oeis-a239207.R1.H1.lean"]
assert proof["bytes"] == 502668
assert proof["sha256"] == "457a4be10b56e6e750b91470208a7f785cbc15fc32933119a7c97ac37eb2ce27"
assert json.loads(Path("data/catalog.json").read_bytes())["meta"]["upstreamCommit"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
Path(sys.argv[1], "checked-inputs.json").write_text(json.dumps(inputs, indent=2) + "\n", encoding="utf-8")
PY
cp "$leaf" "$result/source.lean"
python3 -I tools/lint.py "$leaf" data/catalog.json > "$result/lint.json"
python3 -I - "$result/lint.json" "$module" <<'PY'
import json
import sys
from pathlib import Path
v = json.loads(Path(sys.argv[1]).read_bytes())
assert v["ok"] and v["imports"] == sys.argv[2] and v["target"] == "OMA.R_oeis_a239207_R1.H1", v
PY

cd "$formal"
test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
lean --version | tee "$result/lean-version.txt"
grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' "$result/lean-version.txt"

# Configure the same libraries, in the same order, as the pinned checker.
python3 -I - <<'PY'
from pathlib import Path

p = Path("lakefile.toml")
text = p.read_text(encoding="utf-8")
for lib in ("OMAReductions", "OMAStatements"):
    Path(lib).mkdir(exist_ok=True)
    name = f'name = "{lib}"'
    opts = "leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }"
    globs = f'globs = ["{lib}.+"]'
    if name not in text:
        text += f"\n[[lean_lib]]\n{name}\n{globs}\n{opts}\n"
    elif globs + "\n" + opts not in text:
        text = text.replace(globs + "\n", globs + "\n" + opts + "\n", 1)
p.write_text(text, encoding="utf-8")
PY
lean --run "$canonical/tools/oma_stage.lean" "$canonical" "$module" > "$result/stage.log" 2>&1
sha256sum --check <<'HASHES'
c389ee8c5bc8404fbcd3ed7832a59e4ad01468259f3e4790090db603b0489c31  OMAStatements/S_oeis_a239207.lean
3a0d660922909d4598a0cc60c78e5ffa61a5e7948e8db15238d2cb45f175d992  OMAReductions/R_oeis_a239207_R1.lean
HASHES
printf 'lake build %s\n' "$module" > "$result/prerequisite-command.txt"
if lake build "$module" > "$result/prerequisite-build.log" 2>&1; then
  printf '0\n' > "$result/prerequisite-exit-code.txt"
else
  rc=$?
  printf '%d\n' "$rc" > "$result/prerequisite-exit-code.txt"
  tail -100 "$result/prerequisite-build.log"
  exit "$rc"
fi
sha256sum .lake/build/lib/lean/{OMAStatements/S_oeis_a239207,OMAReductions/R_oeis_a239207_R1}.olean > "$result/prerequisite-objects.sha256"
# Retain original Lake products for reproducibility on matching pinned runners.
python3 -I - "$result" <<'PY'
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile
import sys
root = Path(".lake/build")
with ZipFile(Path(sys.argv[1]) / "prerequisite-lake-products.zip", "w", ZIP_DEFLATED) as out:
    for folder, name in (("OMAStatements", "S_oeis_a239207"), ("OMAReductions", "R_oeis_a239207_R1")):
        for file in sorted(root.rglob(name + ".*")):
            if file.parent.name == folder and file.is_file():
                out.write(file, file.as_posix())
PY

cd "$canonical"
printf 'OMA_FC=%q bash tools/check.sh %q %q\n' "$formal" "$leaf" "$result/verdict.json" > "$result/command.txt"
rc=0
OMA_FC="$formal" bash tools/check.sh "$leaf" "$result/verdict.json" > "$result/stock.stdout.log" 2> "$result/stock.stderr.log" || rc=$?
printf '%d\n' "$rc" > "$result/stock-exit-code.txt"
cat "$result/stock.stdout.log" "$result/stock.stderr.log"
if test -f "$result/verdict.json"; then cat "$result/verdict.json"; fi
test "$rc" -eq 0
test -z "$(git status --porcelain)"
python3 -I - "$result" "$leaf" "$module" <<'PY'
import json
import re
import sys
from pathlib import Path

out, leaf, module = sys.argv[1:]
v = json.loads(Path(out, "verdict.json").read_bytes())
assert v["ok"] is True and v["verdict"] == "accepted" and v["errors"] == [], v
assert (v["file"], v["theorem"], v["imports"], v["target"]) == (leaf, "OMA.solution", module, "OMA.R_oeis_a239207_R1.H1"), v
assert v["reason"] == "kernel accepted; axioms within propext, Classical.choice, Quot.sound", v
report = re.search(r"'?OMA\.solution'? depends on axioms: \[([^\]]*)\]", v["log"])
if report is None:
    assert re.search(r"'?OMA\.solution'? does not depend on any axioms", v["log"]), v["log"]
    axioms = []
else:
    axioms = [s.strip() for s in report.group(1).split(",") if s.strip()]
assert set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}, axioms
Path(out, "axiom-audit.json").write_text(json.dumps({"theorem": "OMA.solution", "axioms": axioms}, indent=2) + "\n", encoding="utf-8")
PY
