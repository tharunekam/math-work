#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 PYTHONUTF8=1
export OMA_CHECK_GIT_SOURCE=1
workspace=$PWD
canonical=$workspace/canonical
formal=$workspace/formal
result=$workspace/result
request_dir=$workspace/harness/verification/erdos1052/registered-3761/session-91b7
mkdir -p "$result"
test "$(command -v timeout)" = /usr/bin/timeout
test "$(python3 -I -c 'import os; print(os.name)')" = posix
test "$(git -C "$formal" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$formal/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
cd "$canonical"
test "$(git rev-parse HEAD)" = "$PROOF_COMMIT"
test "$(git rev-parse "$PROOF_COMMIT^")" = "$REDUCTION_COMMIT"
test "$(git rev-parse "$REDUCTION_COMMIT^")" = "$BASE"
# The Windows bootstrap and MSYS Git can read different global configurations.
# Set the byte policy in this checkout before a commit switch writes the sources.
test -z "$(git status --porcelain)"
git config --local core.autocrlf false
git config --local core.eol lf
git checkout-index --force --all --index
git checkout --quiet --detach "$BASE"
python3 -I - "$request_dir/request.json" "$result/checker-pins.json" <<'PY'
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

request_path, receipt_path = map(Path, sys.argv[1:])
request = json.loads(request_path.read_bytes())
pins = request["checker_blobs"]
required = {
    "tools/check.sh",
    "tools/oma_stage.lean",
    "tools/lint.py",
    "tools/proof_checkout.py",
    "tools/oma_guard.lean",
}
assert set(pins) == required, "Incomplete or unexpected checker pins"
rows = []
for filename, expected in sorted(pins.items()):
    assert re.fullmatch(r"[0-9a-f]{40}", expected), filename
    data = Path(filename).read_bytes()
    stored = subprocess.check_output(["git", "rev-parse", "HEAD:" + filename], text=True).strip()
    actual = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    rows.append({"path": filename, "expected_blob": expected, "git_blob": stored,
                 "raw_blob": actual, "sha256": hashlib.sha256(data).hexdigest()})
receipt = {"base": request["base"], "files": rows,
           "passed": all(row["expected_blob"] == row["git_blob"] == row["raw_blob"] for row in rows)}
receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
assert receipt["passed"], receipt
PY
python3 -I -c 'import json; assert json.load(open("data/catalog.json"))["meta"]["upstreamCommit"]=="9097e2f90e66d2f6244209cb1c07f7120d17ec53"'
git ls-tree -r HEAD -- tools > "$result/checker-tree.txt"
cp "$request_dir/request.json" "$result/request.json"
cp "$request_dir/ancestor-paths.json" "$result/ancestor-paths.json"
git -C "$workspace/harness" rev-parse HEAD > "$result/research-commit.txt"
(cd "$formal" && lean --version) > "$result/lean-version.txt"
grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' "$result/lean-version.txt"

# Prime the same accepted ancestor libraries configured by stock tools/check.sh.
(cd "$formal" && python3 -I - <<'PY'
from pathlib import Path
p = Path("lakefile.toml")
text = p.read_text(encoding="utf-8")
with p.open("a", encoding="utf-8", newline="\n") as out:
    for lib in ("OMAStatements", "OMAReductions"):
        Path(lib).mkdir(exist_ok=True)
        if f'name = "{lib}"' not in text:
            out.write(f'\n[[lean_lib]]\nname = "{lib}"\nglobs = ["{lib}.+"]\n')
            out.write('leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
PY
)

verify() {
  local no=$1 file=$2 blob=$3 sha=$4 module=$5 name=$6 commit=$7 target=$8 parent folder rc=0
  folder="$result/file-$no"
  mkdir -p "$folder"
  parent=$(git rev-parse HEAD)
  printf '%s\n' "$parent" > "$folder/parent.txt"
  test -z "$(git status --porcelain)"
  test -z "$(git ls-tree "$parent" -- "$file")"
  test "$(git rev-parse "$commit^")" = "$parent"
  git checkout --quiet --detach "$commit"
  test "$(git rev-parse HEAD)" = "$commit"
  test "$(git diff --name-status "$parent" HEAD)" = "$(printf 'A\t%s' "$file")"
  test "$(git rev-parse "HEAD:$file")" = "$blob"
  test "$(git hash-object --no-filters "$file")" = "$blob"
  printf '%s  %s\n' "$sha" "$file" | sha256sum -c -
  test -z "$(git status --porcelain)"
  printf '%s\n' "$file" > "$folder/source-path.txt"
  git rev-parse HEAD > "$folder/commit.txt"
  git cat-file commit HEAD > "$folder/commit-object.txt"
  cp "$file" "$folder/source.lean"
  git hash-object --no-filters "$file" > "$folder/source.git-blob"
  sha256sum "$file" > "$folder/source.sha256"
  python3 -I tools/proof_checkout.py "$file"
  (cd "$formal" && lean --run "$canonical/tools/oma_stage.lean" "$canonical" "$module" --git && lake build "$module") > "$folder/prerequisite-build.log" 2>&1 || {
    tail -100 "$folder/prerequisite-build.log"
    exit 2
  }
  printf 'OMA_FC=%q bash tools/check.sh %q %q\n' "$formal" "$file" "$folder/verdict.json" > "$folder/command.txt"
  date -u +%FT%TZ > "$folder/started.txt"
  OMA_FC="$formal" bash tools/check.sh "$file" "$folder/verdict.json" > "$folder/stdout.log" 2> "$folder/stderr.log" || rc=$?
  date -u +%FT%TZ > "$folder/finished.txt"
  printf '%d\n' "$rc" > "$folder/exit-code.txt"
  cat "$folder/stdout.log" "$folder/stderr.log"
  if test -f "$folder/verdict.json"; then cat "$folder/verdict.json"; fi
  test "$rc" -eq 0
  python3 -I - "$folder/verdict.json" "$file" "$name" "$module" "$target" <<'PY'
import json
import re
import sys
from pathlib import Path
path, filename, theorem, imports, target = sys.argv[1:]
v = json.loads(Path(path).read_bytes())
assert v["ok"] is True and v["verdict"] == "accepted", v
assert (v["file"], v["theorem"], v["imports"]) == (filename, theorem, imports), v
assert v["target"] == target, v
if filename.startswith("reductions/"):
    assert len(v["hypotheses"]) == 2, v
assert not re.search(r"(?m)^.*:\d+:\d+: warning:", v["log"]), v
parts = re.split(r"(?m)^OMA_AUDIT_[0-9a-f]{32}$", v["log"])
assert len(parts) >= 2, v
audit = " ".join(parts[-1].split())
match = re.fullmatch(re.escape(f"'{theorem}'") + r" (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", audit)
assert match, audit
assert {s.strip() for s in (match[1] or "").split(",") if s.strip()} <= {"propext", "Classical.choice", "Quot.sound"}, audit
PY
}

verify 1 reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R3.H2.R1.H1.R1.H2.R1.lean 71835d077375974bd35f302d4e8a326c39a1df51 7a5abe43709f27b1b2207576086399f2a11eddefefb4411d4571fbe3d8195f7e OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1 OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1.main "$REDUCTION_COMMIT" OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1.H2
verify 2 proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R3.H2.R1.H1.R1.H2.R1.H1.lean ce148994dc7fcfaaf7ed243cd801260339541ab4 b43de9cc7fa4dd39f4eb66678dec6e39141a9ff397f47750a20696d214931b5b OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1 OMA.solution "$PROOF_COMMIT" OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1.H1
