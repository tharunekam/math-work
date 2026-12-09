#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH"
export LC_ALL=C.UTF-8 PYTHONUTF8=1
unset OMA_CHECK_GIT_SOURCE
workspace=$PWD
canonical=$workspace/canonical
formal=$workspace/formal
result=$workspace/result
manifest=$workspace/harness/verification/erdos1052/registered11-windows-d20f94/inputs.json
mkdir -p "$result"
trap 'rc=$?; date -u +%FT%TZ > "$result/finished.txt"; printf "%d\n" "$rc" > "$result/driver-exit-code.txt"' EXIT
date -u +%FT%TZ > "$result/started.txt"
exec > >(tee "$result/driver.stdout.log") 2> >(tee "$result/driver.stderr.log" >&2)

test "$(command -v timeout)" = /usr/bin/timeout
test "$(python3 -I -c 'import os; print(os.name)')" = posix
cd "$canonical"
test "$(git rev-parse HEAD)" = 7b1db2540e5d46c55cfa1f207a7555646b8fe2aa
test "$(git rev-parse HEAD^)" = 240d9645938f397591611abef71160bea827a7bf
test "$(git rev-parse 'HEAD^{tree}')" = 595fbf8a4bf6093be257464d2f8df3f6f4b1bfc6
git cat-file commit HEAD > "$result/fork-commit.txt"
git diff --no-renames --name-status HEAD^ HEAD > "$result/tree-delta.txt"
test -z "$(git status --porcelain)"

rm -f "$result/cases.tsv"
python3 -I - "$manifest" "$result" <<'PY'
from hashlib import sha1, sha256
import json
from pathlib import Path
import subprocess
import sys

m = json.loads(Path(sys.argv[1]).read_bytes())
out = Path(sys.argv[2])
expected = sorted("A\t" + c["file"] for c in m["cases"])
assert sorted((out / "tree-delta.txt").read_text().splitlines()) == expected
assert json.loads(Path("data/catalog.json").read_bytes())["meta"]["upstreamCommit"] == m["formal"]
pins = dict(m["ancestors"])
pins["tools/check.sh"] = m["checker"]
record = {}
for i, case in enumerate(m["cases"], 1):
    directory = out / f"case-{i}"
    directory.mkdir(exist_ok=True)
    path = Path(case["file"])
    data = path.read_bytes()
    assert sha256(data).hexdigest() == case["sha256"]
    (directory / "source.lean").write_bytes(data)
    pins[str(path)] = case["blob"]
    subprocess.run([sys.executable, "-I", "tools/proof_checkout.py", str(path)], check=True)
    lint = subprocess.check_output([sys.executable, "-I", "tools/lint.py", str(path), "data/catalog.json"])
    (directory / "lint.json").write_bytes(lint)
    v = json.loads(lint)
    assert v["ok"] is True and (v["target"], v["imports"]) == (case["target"], case["module"]), v
    with (out / "cases.tsv").open("a", encoding="ascii") as table:
        print(i, case["file"], case["module"], sep="\t", file=table)

for path, blob in pins.items():
    data = Path(path).read_bytes()
    actual = sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    assert blob == actual, path
    assert subprocess.check_output(["git", "rev-parse", "HEAD:" + path], text=True).strip() == blob, path
    if path in m["ancestors"]:
        assert subprocess.check_output(["git", "rev-parse", "HEAD^:" + path], text=True).strip() == blob
    record[path] = {"git_blob": blob, "sha256": sha256(data).hexdigest(), "bytes": len(data)}
(out / "checked-inputs.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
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
modules=()
while IFS=$'\t' read -r index leaf module; do
  modules+=("$module")
  lean --run "$canonical/tools/oma_stage.lean" "$canonical" "$module" > "$result/case-$index/stage.log" 2>&1
done < "$result/cases.tsv"
python3 -I - "$manifest" "$canonical" "$result" <<'PY'
import json
from hashlib import sha256
from pathlib import Path
import re
import sys

manifest, canonical, out = map(Path, sys.argv[1:])
staged = {}
for path in json.loads(manifest.read_bytes())["ancestors"]:
    module = "R_" + re.sub(r"[^A-Za-z0-9_]", "_", Path(path).stem)
    target = Path("OMAReductions") / (module + ".lean")
    data = target.read_bytes()
    assert data == (canonical / path).read_bytes(), path
    staged[str(target)] = sha256(data).hexdigest()
(out / "staged-sources.json").write_text(json.dumps(staged, indent=2) + "\n", encoding="utf-8")
PY

prebuild=0
lake build "${modules[@]}" > "$result/prerequisite-build.log" 2>&1 || prebuild=$?
printf '%d\n' "$prebuild" > "$result/prerequisite-exit-code.txt"
tail -40 "$result/prerequisite-build.log"
cd "$canonical"
all_pass=1
while IFS=$'\t' read -r index leaf module; do
  directory="$result/case-$index"
  printf 'OMA_FC=%q bash tools/check.sh %q %q\n' "$formal" "$leaf" "$directory/verdict.json" > "$directory/command.txt"
  rc=0
  OMA_FC="$formal" bash tools/check.sh "$leaf" "$directory/verdict.json" > "$directory/stock.stdout.log" 2> "$directory/stock.stderr.log" || rc=$?
  printf '%d\n' "$rc" > "$directory/stock-exit-code.txt"
  if [[ $rc != 0 ]]; then all_pass=0; fi
  if [[ -s "$directory/verdict.json" ]]; then cat "$directory/verdict.json"; fi
done < "$result/cases.tsv"
test -z "$(git status --porcelain)"
python3 -I - "$manifest" "$result" <<'PY'
import json
from pathlib import Path
import re
import sys

manifest, out = map(Path, sys.argv[1:])
allowed = {"propext", "Classical.choice", "Quot.sound"}
records = []
for index, c in enumerate(json.loads(manifest.read_bytes())["cases"], 1):
    directory = out / f"case-{index}"
    v = json.loads((directory / "verdict.json").read_bytes())
    assert (directory / "stock-exit-code.txt").read_text().strip() == "0", v
    assert v["ok"] is True and v["verdict"] == "accepted" and v["errors"] == [], v
    assert (v["file"], v["theorem"], v["imports"], v["target"]) == (c["file"], "OMA.solution", c["module"], c["target"]), v
    assert v["reason"] == "kernel accepted; axioms within propext, Classical.choice, Quot.sound", v
    report = re.search(r"'?OMA\.solution'? depends on axioms: \[([^\]]*)\]", v["log"])
    if report is None:
        assert re.search(r"'?OMA\.solution'? does not depend on any axioms", v["log"]), v["log"]
        axioms = []
    else:
        axioms = [axis.strip() for axis in report.group(1).split(",") if axis.strip()]
    assert set(axioms) <= allowed, axioms
    records.append({"source": c["file"], "git_blob": c["blob"], "target": c["target"], "axioms": axioms})
(out / "accepted.json").write_text(json.dumps(records, indent=2) + "\n", encoding="utf-8")
PY
test "$all_pass" = 1
