#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 OMA_CHECK_GIT_SOURCE=1 PYTHONUTF8=1
workspace=$PWD
canonical=$workspace/canonical
formal=$workspace/formal
result=$workspace/result
if [[ "$SCOPE" = original ]]; then
  parent='reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.lean'
  reduction='reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R1.lean'
  child='proofs/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R1.H1.lean'
  parent_blob=2150a04f5e8de94335121fa6b1e97b2f2e2515d3
  reduction_blob=0157684385578417e6d6891a8e007ca78f0be708
  child_blob=9c78093bf412e4fa2a8687225d213d55b94c8525
  module='OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2'
elif [[ "$SCOPE" = unbounded ]]; then
  parent='reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R1.lean'
  reduction='reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R1.H2.R1.lean'
  child='proofs/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R1.H2.R1.H1.lean'
  parent_blob=0157684385578417e6d6891a8e007ca78f0be708
  reduction_blob=ec488bbf869073fadf43f117bc9d39d55020944b
  child_blob=b172ef62b3ebb3c6a290cb39ebe15b357259837d
  module='OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1'
else
  exit 2
fi
newmodule="${module}_H2_R1"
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
  if [[ "$SCOPE" = unbounded ]]; then printf 'M\t%s\n' "$parent"; fi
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
