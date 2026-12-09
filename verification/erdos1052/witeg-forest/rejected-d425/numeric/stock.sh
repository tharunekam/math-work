#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 PYTHONUTF8=1
export OMA_CHECK_GIT_SOURCE=1
workspace=$PWD
canonical=$workspace/canonical
formal=$workspace/formal
result=$workspace/result
source_dir=$workspace/harness/verification/erdos1052/witeg-forest/rejected-d425/numeric
mkdir -p "$result"
test "$(command -v timeout)" = /usr/bin/timeout
test "$(python3 -I -c 'import os; print(os.name)')" = posix
test "$(git -C "$formal" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$formal/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
cd "$canonical"
test "$(git rev-parse HEAD)" = "$BASE"
test "$(git hash-object tools/check.sh)" = 811104a5e4640936c6756b6af84cebb84c13f9bc
test "$(git hash-object tools/oma_stage.lean)" = e0e6064c6c70e6e184a9186571a4a4131bfc128b
test "$(git hash-object tools/lint.py)" = 1de1860775096b64aa201a05483e73a5b8309d61
python3 -I -c 'import json; assert json.load(open("data/catalog.json"))["meta"]["upstreamCommit"]=="9097e2f90e66d2f6244209cb1c07f7120d17ec53"'
git ls-tree -r HEAD -- tools > "$result/checker-tree.txt"
git -C "$workspace/harness" rev-parse HEAD > "$result/research-commit.txt"
test "$(git hash-object reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.lean)" = 462eef694d7f0a3cfb9cfe1665bcb5d54a38f66a
test "$(git hash-object reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.lean)" = aa7d9c0cbbeb3fe7db2bcb7aa70a9763d624a7e9
test "$(git hash-object reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.lean)" = 7557a36b223217b7e4f5e979d16827ab9dac20a4
test "$(git hash-object reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean)" = 6749b7d479104e1cb4ce76997a4b44c17f0fc9e1
test "$(git hash-object reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean)" = 45693c5e2406ee85567c60885f15dfabfb05308c
test "$(git hash-object reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.lean)" = 680f66c71e57ae14821569f8d404fff379496404
test "$(git hash-object reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.lean)" = bdba04464ad637038212f8662c190f08cdf74077
test "$(git hash-object reductions/Erdos1052.erdos_1052.R1.H2.R1.lean)" = 9a775dfe13dc1cb9b6a25ce9198272af8b55f882
test "$(git hash-object reductions/Erdos1052.erdos_1052.R1.lean)" = 10c01c7ff558c9e08596993653aaa0a764ad4189
test "$(git hash-object tools/check.sh)" = 811104a5e4640936c6756b6af84cebb84c13f9bc
test "$(git hash-object tools/lint.py)" = 1de1860775096b64aa201a05483e73a5b8309d61
test "$(git hash-object tools/oma_stage.lean)" = e0e6064c6c70e6e184a9186571a4a4131bfc128b
test "$(git hash-object tools/proof_checkout.py)" = a76434322d636a059bee6892d474ebcd23d03242
test "$(git hash-object data/catalog.json)" = 9c9b1d20803851094031450fef9edfa7c1ff393a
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
  local no=$1 file=$2 blob=$3 sha=$4 module=$5 name=$6 input=$7 target=$8 parent folder rc=0
  folder="$result/file-$no"
  mkdir -p "$folder"
  parent=$(git rev-parse HEAD)
  printf '%s\n' "$parent" > "$folder/parent.txt"
  test -z "$(git status --porcelain)"
  test -z "$(git ls-tree HEAD -- "$file")"
  test "$(git hash-object "$input")" = "$blob"
  mkdir -p "$(dirname "$file")"
  cp "$input" "$file"
  printf '%s  %s\n' "$sha" "$file" | sha256sum -c -
  git add --sparse -- "$file"
  git diff --cached --check
  test "$(git diff --cached --name-status)" = "$(printf 'A\t%s' "$file")"
  git -c user.name='Math fleet checker' -c user.email='checker@localhost' commit -qm "[problem-Erdos1052.erdos_1052][sess-20261208-2219-d425] verify $file"
  test "$(git rev-parse 'HEAD^')" = "$parent"
  test "$(git rev-parse "HEAD:$file")" = "$blob"
  test -z "$(git status --porcelain)"
  git -C "$workspace/harness" rev-parse HEAD > "$folder/source-commit.txt"
  printf '%s  %s\n' "$sha" "$file" > "$folder/source.sha256"
  printf '%s\n' "$blob" > "$folder/source.git-blob"
  printf '%s\n' "$input" > "$folder/source-path.txt"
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

verify 1 proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.H3.lean 4fa8ce5e4facdc1080fba1160ff4fb08ea1aa086 e983c31d9538c6a8c6d4d640e33eef5224bc7ae54e11cfdc6f7bc44cb5ee33d5 OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1 OMA.solution "$source_dir/registered.lean" OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1.H3
