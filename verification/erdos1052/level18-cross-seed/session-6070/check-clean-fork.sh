#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 PYTHONUTF8=1
export OMA_CHECK_GIT_SOURCE=1
workspace=$PWD
canonical=$workspace/canonical
formal=$workspace/formal
result=$workspace/result
mkdir -p "$result"
test "$(command -v timeout)" = /usr/bin/timeout
test "$(python3 -I -c 'import os; print(os.name)')" = posix
test "$(git -C "$formal" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$formal/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
cd "$canonical"
test "$(git rev-parse HEAD)" = "$FORK_HEAD"
test "$(git rev-parse HEAD^)" = "$FIRST"
test "$(git rev-parse HEAD^^)" = "$BASE"
test "$(git rev-list --count "$BASE..$FORK_HEAD")" -eq 2
test "$(git hash-object tools/check.sh)" = 811104a5e4640936c6756b6af84cebb84c13f9bc
test "$(git hash-object tools/oma_stage.lean)" = e0e6064c6c70e6e184a9186571a4a4131bfc128b
test "$(git hash-object tools/lint.py)" = 1de1860775096b64aa201a05483e73a5b8309d61
python3 -I -c 'import json; assert json.load(open("data/catalog.json"))["meta"]["upstreamCommit"]=="9097e2f90e66d2f6244209cb1c07f7120d17ec53"'
git ls-tree -r HEAD -- tools > "$result/checker-tree.txt"
git -C "$workspace/harness" rev-parse HEAD > "$result/research-commit.txt"
test "$(git hash-object reductions/Erdos1052.erdos_1052.R1.lean)" = 10c01c7ff558c9e08596993653aaa0a764ad4189
test "$(git hash-object reductions/Erdos1052.erdos_1052.R1.H2.R1.lean)" = 9a775dfe13dc1cb9b6a25ce9198272af8b55f882
test "$(git hash-object reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean)" = dd8a4a6af2d243cac340f70e7afbbe40cb9192bb
test "$(git hash-object reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.lean)" = f8a45ed409ecd994fdd0ad3d387956387a3cb379
test "$(git hash-object reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.lean)" = 0a2e3b5208481e186185403d3f0e0d54d7153ff3
test "$(git hash-object reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.lean)" = 7885ea4e851a51301696a46a1d26ab7d98a96fcd
test "$(git hash-object reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.lean)" = 4f6cc7dbbdf54a51b57dec67a0dc192362615a97
test "$(git hash-object reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.lean)" = 493f5f06973d30c3174afe5c676571fb28c66277
test "$(git hash-object reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R1.lean)" = ca08ed2056221fea2c9ea9a5fe5c85283f902c55
test "$(git hash-object reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean)" = b99fc802e3523dc190c9b3b15da1d30e6fbb290f
test "$(git hash-object reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.lean)" = 9fe347143a2c68bbd50233f7813a850b3d3ad1c0
test "$(git hash-object data/catalog.json)" = 9c9b1d20803851094031450fef9edfa7c1ff393a
test "$(git hash-object tools/proof_checkout.py)" = a76434322d636a059bee6892d474ebcd23d03242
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
  git checkout -q --detach "$commit"
  test "$(git rev-parse HEAD)" = "$commit"
  parent=$(git rev-parse HEAD^)
  printf '%s\n' "$parent" > "$folder/parent.txt"
  test -z "$(git status --porcelain)"
  test "$(git diff --name-status HEAD^ HEAD)" = "$(printf 'A\t%s' "$file")"
  test "$(git rev-parse "HEAD:$file")" = "$blob"
  test "$(git hash-object "$file")" = "$blob"
  printf '%s  %s\n' "$sha" "$file" | sha256sum -c -
  git -C "$workspace/harness" rev-parse HEAD > "$folder/source-commit.txt"
  printf '%s  %s\n' "$sha" "$file" > "$folder/source.sha256"
  printf '%s\n' "$blob" > "$folder/source.git-blob"
  printf '%s\n' "$file" > "$folder/source-path.txt"
  git rev-parse HEAD > "$folder/commit.txt"
  git cat-file commit HEAD > "$folder/commit-object.txt"
  cp "$file" "$folder/source.lean"
  python3 -I tools/proof_checkout.py "$file"
  python3 -I tools/lint.py "$file" data/catalog.json > "$folder/lint.json"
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
assert not re.search(r"(?im)(?:^|\s)warning:", v["log"]), v
if filename.startswith("reductions/"):
    assert v["type"] == "reduction" and len(v["hypotheses"]) == 2, v
else:
    assert v["type"] == "step", v
parts = re.split(r"(?m)^OMA_AUDIT_[0-9a-f]{32}$", v["log"])
assert len(parts) >= 2, v
audit = " ".join(parts[-1].split())
match = re.fullmatch(re.escape(f"'{theorem}'") + r" (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", audit)
assert match, audit
assert {s.strip() for s in (match[1] or "").split(",") if s.strip()} <= {"propext", "Classical.choice", "Quot.sound"}, audit
PY
}

verify 1 reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.lean 92415cf8494b1b8c9368c901fa3476fe02808885 f5e5aaf9737fdb4e2a80d08702b2503a0e88309f04b851c9be229a78706a8e88 OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1 OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.main "$FIRST" OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1

verify 2 proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.lean 2f8dd6ae06f58a1818b8727af4fdcbae67f83922 5f01e85533a64f88ac95169e26812cc0534a30526cdf31aa187dcf254fb5d53e OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1 OMA.solution "$FORK_HEAD" OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1
