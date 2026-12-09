#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 OMA_CHECK_GIT_SOURCE=1 PYTHONUTF8=1
workspace=$PWD
canonical=$workspace/canonical
formal=$workspace/formal
result=$workspace/result
reduction=reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H3.R1.lean
module=OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
mkdir -p "$result"
timeout --version > "$result/timeout-version.txt"
test "$(python3 -I -c 'import os; print(os.name)')" = posix
test "$(git -C "$formal" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$formal/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
cd "$canonical"
test "$(git rev-parse HEAD)" = "$PROOF_COMMIT"
git merge-base --is-ancestor "$BASE" "$PROOF_COMMIT"
git diff --no-renames --name-status "$BASE" "$PROOF_COMMIT" | sort > "$result/changed-files.txt"
diff -u --strip-trailing-cr <(printf 'A\t%s\n' "$reduction") "$result/changed-files.txt"
test -z "$(git status --porcelain)"
test "$(git rev-parse HEAD^{tree})" = "$EXPECTED_TREE"
test "$(git hash-object "$reduction")" = 4d2af9cb334c0ae2f5ba196359fce3133a22ba19
test "$(git rev-parse HEAD:tools/check.sh)" = 811104a5e4640936c6756b6af84cebb84c13f9bc
test "$(git rev-parse HEAD:tools/leanfast.py)" = 8abb96b186191351c5dc9fc3bb20a794226cf80a
test "$(git rev-parse HEAD:tools/lint.py)" = 1de1860775096b64aa201a05483e73a5b8309d61
test "$(git rev-parse HEAD:tools/oma_audit.lean)" = 9015b86e89b0de2725b18088f46a3bdc330b3a7b
test "$(git rev-parse HEAD:tools/oma_stage.lean)" = e0e6064c6c70e6e184a9186571a4a4131bfc128b
test "$(git rev-parse HEAD:tools/prooflen.py)" = 989a33b2cd9cbda33b76a0ce6d33d7b39129a264
test "$(git rev-parse HEAD:reductions/Erdos19.erdos_19.R1.lean)" = 95a988d06f715cf10f919c88379675cc1cf66a17
test "$(git rev-parse HEAD:reductions/Erdos19.erdos_19.R1.H1.R1.lean)" = f95ec8c28fd43a47541c870a800629fcd036127e
test "$(git rev-parse HEAD:reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.lean)" = 5e8765eac830cb0170de98a9d4bb6bf7ea4c3422
test "$(git rev-parse HEAD:reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.lean)" = 1671ac0cf615d56fe0dbf4df111ff39bbf9613f2
test "$(git rev-parse HEAD:reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.lean)" = 9eb9e29cb236c9adb5fb9190e16d95737edbcba5
test "$(git rev-parse HEAD:reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.lean)" = f3cac281fb9fcb974130eab69812ca32563ee094
printf '%s  %s\n' 'f402e815692ff328a5e4eb89cd83a76778c13f55355bfde431d69cd3c4811367' "$reduction" | sha256sum -c - | tee "$result/source-sha256.txt"
git rev-parse HEAD HEAD^ HEAD^{tree} "$BASE" > "$result/commits.txt"
git ls-tree -r HEAD -- tools > "$result/checker-tree.txt"
(cd "$formal" && lean --version) > "$result/lean-version.txt"
grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 "$result/lean-version.txt"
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

warm() {
  local name=$1 label=$2 rc=0
  printf 'lean --run %q %q %q --git\nlake build %q\n' "$canonical/tools/oma_stage.lean" "$canonical" "$name" "$name" >"$result/$label-command.txt"
  (cd "$formal" && lean --run "$canonical/tools/oma_stage.lean" "$canonical" "$name" --git && lake build "$name") >"$result/$label-stdout.log" 2>"$result/$label-stderr.log" || rc=$?
  printf '%d\n' "$rc" >"$result/$label-exit.txt"
  if [[ "$rc" != 0 ]]; then cat "$result/$label-stdout.log" "$result/$label-stderr.log"; fi
  return "$rc"
}
warm "$module" parent-build
printf 'OMA_CHECK_GIT_SOURCE=1 OMA_FC=%q bash tools/check.sh %q %q\n' "$formal" "$reduction" "$result/verdict.json" > "$result/command.txt"
rc=0
OMA_FC="$formal" bash tools/check.sh "$reduction" "$result/verdict.json" >"$result/stdout.log" 2>"$result/stderr.log" || rc=$?
printf '%d\n' "$rc" >"$result/exit.txt"
cat "$result/stdout.log" "$result/stderr.log"
test -s "$result/verdict.json" && cat "$result/verdict.json"
test "$rc" = 0
python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); assert d["ok"] and d["verdict"]=="accepted" and d["file"]==sys.argv[2] and not d["errors"],d' "$result/verdict.json" "$reduction"
