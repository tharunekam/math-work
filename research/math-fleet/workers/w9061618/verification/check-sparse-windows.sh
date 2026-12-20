#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 PYTHONUTF8=1 OMA_CHECK_GIT_SOURCE=1
workspace=$PWD
canonical=$workspace/canonical
formal=$workspace/formal
result=$workspace/result
reduction=reductions/Erdos39.erdos_39.R3.H2.R1.lean
child=proofs/Erdos39.erdos_39.R3.H2.R1.H1.lean
module=OMAReductions.R_Erdos39_erdos_39_R3
mkdir -p "$result"
test "$(command -v timeout)" = /usr/bin/timeout
test "$(python3 -I -c 'import os; print(os.name)')" = posix
test "$(git -C "$formal" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$formal/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
cd "$canonical"
test "$(git rev-parse HEAD)" = "$PROOF_COMMIT"
test "$(git rev-parse HEAD^)" = e25a55a0133591e7a1ee62b3104b8cacafc20311
git merge-base --is-ancestor "$BASE" "$PROOF_COMMIT"
git diff --no-renames --name-status "$BASE" "$PROOF_COMMIT" | sort > "$result/changed-files.txt"
printf 'A\t%s\n' "$child" "$reduction" | sort > "$result/expected-changed-files.txt"
diff -u --strip-trailing-cr "$result/expected-changed-files.txt" "$result/changed-files.txt"
test -z "$(git status --porcelain)"
test "$(git rev-parse HEAD^{tree})" = "$EXPECTED_TREE"
test "$(git hash-object "$reduction")" = 861478b43905bc954d649d9959f298310b2b3ed7
test "$(git hash-object "$child")" = 39e5080c2fb172036013fdb6fe691043113bc82f
test "$(git hash-object reductions/Erdos39.erdos_39.R3.lean)" = c8616e3b395d92d2056614922532d68099a92111
printf '%s  %s\n' 4ca194b8ec846f9c4e0a2e6ae0e59b808b39d1574d9c4768bccec86ace89ed3e "$reduction" 1037a89ed618517957555ac54e3dc4cc1c548c6c6ed07aeccf9ffeb842455de2 "$child" | sha256sum -c - | tee "$result/source-sha256.txt"
git rev-parse HEAD HEAD^ "$BASE" > "$result/commits.txt"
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

(cd "$formal" && lean --run "$canonical/tools/oma_stage.lean" "$canonical" "$module" --git && lake build "$module") > "$result/prerequisite-build.log" 2>&1 || {
  tail -100 "$result/prerequisite-build.log"
  exit 2
}
for label in reduction h1; do
  if [[ "$label" == reduction ]]; then file=$reduction; else file=$child; fi
  printf 'OMA_CHECK_GIT_SOURCE=1 OMA_FC=%q bash tools/check.sh %q %q\n' "$formal" "$file" "$result/$label-verdict.json" > "$result/$label-command.txt"
  cat "$result/$label-command.txt"
  rc=0
  OMA_FC="$formal" bash tools/check.sh "$file" "$result/$label-verdict.json" > "$result/$label-stdout.log" 2> "$result/$label-stderr.log" || rc=$?
  printf '%d\n' "$rc" > "$result/$label-exit.txt"
  printf '%s official checker exit %d\n' "$label" "$rc"
  cat "$result/$label-stdout.log" "$result/$label-stderr.log"
  test -s "$result/$label-verdict.json" && cat "$result/$label-verdict.json"
  test "$rc" -eq 0
  python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); assert d["ok"] and d["verdict"]=="accepted" and d["file"]==sys.argv[2] and not d["errors"], d' "$result/$label-verdict.json" "$file"
done
