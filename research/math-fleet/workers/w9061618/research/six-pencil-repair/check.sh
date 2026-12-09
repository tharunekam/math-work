#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 OMA_CHECK_GIT_SOURCE=1 PYTHONUTF8=1
workspace=$PWD
canonical=$workspace/canonical
formal=$workspace/formal
result=$workspace/result
parent='reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.lean'
reduction='reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H4.R1.lean'
child='proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H4.R1.H1.lean'
parent_blob=f3cac281fb9fcb974130eab69812ca32563ee094
reduction_blob=4ba24d7b62ebe1187827af578fdc9c3e1ab7c7c4
child_blob=1d1f65daeeae2b6c47057adea67cbfa51b8f2243
module='OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1'
newmodule='OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1'
mkdir -p "$result"
timeout --version > "$result/timeout-version.txt"
test "$(python3 -I -c 'import os; print(os.name)')" = posix
test "$(git -C "$formal" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$formal/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
cd "$canonical"
test "$(git rev-parse HEAD)" = "$PROOF_COMMIT"
git merge-base --is-ancestor "$BASE" "$PROOF_COMMIT"
git diff --no-renames --name-status "$BASE" "$PROOF_COMMIT" | sort > "$result/changed-files.txt"
{
  printf 'A\t%s\n' "$child" "$reduction"
} | sort > "$result/expected-files.txt"
diff -u --strip-trailing-cr "$result/expected-files.txt" "$result/changed-files.txt"
test -z "$(git status --porcelain)"
test "$(git rev-parse HEAD^{tree})" = "$EXPECTED_TREE"
test "$(git hash-object "$reduction")" = "$reduction_blob"
test "$(git hash-object "$child")" = "$child_blob"
test "$(git hash-object "$parent")" = "$parent_blob"
sha256sum "$parent" "$reduction" "$child" | tee "$result/source-sha256.txt"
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

# Record both independent official decisions even if a prerequisite produces an error.
warm() {
  local name=$1 label=$2 rc=0
  printf 'lean --run %q %q %q --git\nlake build %q\n' "$canonical/tools/oma_stage.lean" "$canonical" "$name" "$name" >"$result/$label-command.txt"
  (cd "$formal" && lean --run "$canonical/tools/oma_stage.lean" "$canonical" "$name" --git && lake build "$name") >"$result/$label-stdout.log" 2>"$result/$label-stderr.log" || rc=$?
  printf '%d\n' "$rc" >"$result/$label-exit.txt"
  if [[ "$rc" != 0 ]]; then cat "$result/$label-stdout.log" "$result/$label-stderr.log"; fi
  return "$rc"
}
status=0
warm "$module" parent-build || status=1
for label in reduction h1; do
  if [[ "$label" == reduction ]]; then
    file=$reduction
  else
    file=$child
    warm "$newmodule" reducer-build || status=1
  fi
  printf 'OMA_CHECK_GIT_SOURCE=1 OMA_FC=%q bash tools/check.sh %q %q\n' "$formal" "$file" "$result/$label-verdict.json" > "$result/$label-command.txt"
  cat "$result/$label-command.txt"
  rc=0
  OMA_FC="$formal" bash tools/check.sh "$file" "$result/$label-verdict.json" > "$result/$label-stdout.log" 2> "$result/$label-stderr.log" || rc=$?
  printf '%d\n' "$rc" > "$result/$label-exit.txt"
  printf '%s official checker exit %d\n' "$label" "$rc"
  cat "$result/$label-stdout.log" "$result/$label-stderr.log"
  test -s "$result/$label-verdict.json" && cat "$result/$label-verdict.json"
  if [[ "$rc" != 0 ]]; then status=1; continue; fi
  python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); assert d["ok"] and d["verdict"]=="accepted" and d["file"]==sys.argv[2] and not d["errors"] and (not sys.argv[2].startswith("proofs/") or d["theorem"]=="OMA.solution"), d' "$result/$label-verdict.json" "$file" || status=1
done
exit "$status"
