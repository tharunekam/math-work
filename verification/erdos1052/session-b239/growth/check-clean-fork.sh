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
test "$(git rev-parse HEAD~3)" = "$EARLIER_REDUCTION"
test "$(git rev-parse HEAD~4)" = "$CANONICAL_BASE"
test "$(git rev-list --count "$CANONICAL_BASE..$FORK_HEAD")" -eq 4
test "$(git diff --name-only "$CANONICAL_BASE" "$FORK_HEAD" | wc -l)" -eq 4
test "$(git hash-object tools/check.sh)" = 84414348e06261a37e47ac0973cc387e8e8ec182
test "$(git hash-object tools/oma_guard.lean)" = b706f59bb5a3532a0bbff16dc0ca4003d4095aa2
test "$(git hash-object tools/oma_stage.lean)" = e0e6064c6c70e6e184a9186571a4a4131bfc128b
test "$(git hash-object tools/lint.py)" = 1de1860775096b64aa201a05483e73a5b8309d61
python3 -I -c 'import json; assert json.load(open("data/catalog.json"))["meta"]["upstreamCommit"]=="9097e2f90e66d2f6244209cb1c07f7120d17ec53"'
git ls-tree -r HEAD -- tools > "$result/checker-tree.txt"
cp tools/check.sh "$result/check.sh"
cp tools/oma_guard.lean "$result/oma_guard.lean"
git -C "$workspace/harness" rev-parse HEAD > "$result/research-commit.txt"
test "$(git hash-object reductions/Erdos1052.erdos_1052.R2.lean)" = c5f40fc45e3bbb0fe864d5dab587d9088818cec6
test "$(git hash-object reductions/Erdos1052.erdos_1052.R2.H2.R1.lean)" = 5279d321075d0772bcda0c358a0aa773154fe878
test "$(git hash-object reductions/Erdos1052.erdos_1052.R2.H2.R1.H2.R4.lean)" = f7e1afa1db209db34aa8dbc480226de513d3d223
test "$(git hash-object reductions/Erdos1052.erdos_1052.R2.H2.R1.H2.R4.H1.R1.lean)" = 08bf4dd88a259d83697caeb10db08aaae158d8c2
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
  git -C "$workspace/harness" rev-parse HEAD > "$folder/harness-commit.txt"
  git rev-parse HEAD > "$folder/source-commit.txt"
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
assert "OMA guard: ok" in v["log"], v
assert len(v["log"]) < 6000, "stock log reached its truncation boundary"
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

verify 1 reductions/Erdos1052.erdos_1052.R2.H2.R1.H2.R4.H1.R1.lean 08bf4dd88a259d83697caeb10db08aaae158d8c2 27ad426a823434d7a4af3b62b324193d6729c0766a2b6d36e2d1f5da294a4493 OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4 OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4_H1_R1.main "$EARLIER_REDUCTION" OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4.H1

verify 2 proofs/Erdos1052.erdos_1052.R2.H2.R1.H2.R4.H1.R1.H1.lean 662791d8c9f8ae34c4434d19b99a12175fc8ec6d b842c880e7c4306eff90d955b3802dc853f4378ba40269c2c9dfeb348815999a OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4_H1_R1 OMA.solution "$BASE" OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4_H1_R1.H1

verify 3 reductions/Erdos1052.erdos_1052.R2.H2.R1.H2.R4.H1.R1.H2.R1.lean 875adc9edcc4c1a1e0b8fc0735474eed99da3903 0585f70cdbf3d0b3b7b53c7daa6e55f120dd3865e1390e31ba4220b749ccccc6 OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4_H1_R1 OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4_H1_R1_H2_R1.main "$FIRST" OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4_H1_R1.H2

verify 4 proofs/Erdos1052.erdos_1052.R2.H2.R1.H2.R4.H1.R1.H2.R1.H1.lean d6d6e62aa9e89b35d9f31410660fc4df3a8488d9 ee1978da6c53ce4f0cdf617ca26aa85aa7b5f63f316716dbc85dc04d26e88940 OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4_H1_R1_H2_R1 OMA.solution "$FORK_HEAD" OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4_H1_R1_H2_R1.H1
