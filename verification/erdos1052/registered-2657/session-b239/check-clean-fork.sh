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
test "$(git hash-object tools/check.sh)" = 84414348e06261a37e47ac0973cc387e8e8ec182
test "$(git hash-object tools/oma_guard.lean)" = b706f59bb5a3532a0bbff16dc0ca4003d4095aa2
test "$(git hash-object tools/oma_stage.lean)" = e0e6064c6c70e6e184a9186571a4a4131bfc128b
test "$(git hash-object tools/lint.py)" = 1de1860775096b64aa201a05483e73a5b8309d61
python3 -I -c 'import json; assert json.load(open("data/catalog.json"))["meta"]["upstreamCommit"]=="9097e2f90e66d2f6244209cb1c07f7120d17ec53"'
git ls-tree -r HEAD -- tools > "$result/checker-tree.txt"
git -C "$workspace/harness" rev-parse HEAD > "$result/research-commit.txt"
test "$(git hash-object reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R3.H2.R1.H1.R1.lean)" = 48e1c9d4f8ba6cea561ae29525403b2c92aeb877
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

verify 1 reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R3.H2.R1.H1.R1.H1.R1.lean 8c2c176cb2d7c4fdf0c41242e2d9903568d8a5a2 41d06bce5e217c881fe437907bc92e719c56f1758c8dbe0be23bfd791782fe1b OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1 OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1_H1_R1.main "$FIRST" OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1.H1
verify 2 proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R3.H2.R1.H1.R1.H1.R1.H1.lean b9f96a27a0e215d6a4c5d666ddd68a39fb68622b 4908f4dc05c7269e6558729d6f1f7455fe012ae87383f9b1c79f200c8b206b60 OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1_H1_R1 OMA.solution "$FORK_HEAD" OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1_H1_R1.H1
