#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 OMA_CHECK_GIT_SOURCE=1 PYTHONUTF8=1
workspace=$PWD
canonical=$workspace/canonical
formal=$workspace/formal
result=$workspace/result
parent='reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.lean'
reduction='reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R1.lean'
child='proofs/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R1.H1.lean'
parent_blob=2150a04f5e8de94335121fa6b1e97b2f2e2515d3
reduction_blob=0157684385578417e6d6891a8e007ca78f0be708
child_blob=0a1d054096d1a89def5452fc36dae7f15f2b918a
module='OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2'
newmodule="${module}_H2_R1"
mkdir -p "$result"
timeout --version > "$result/timeout-version.txt"
test "$(python3 -I -c 'import os; print(os.name)')" = posix
test "$(git -C "$formal" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$formal/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
cd "$canonical"
test "$(git rev-parse HEAD)" = aedab38309906832255ea02bb250d0b7dc4a82fe
test "$(git rev-parse HEAD^{tree})" = 891763fa3f2ad43dfd10412ccda2fb995bd0cd4e
test "$(git hash-object "$child")" = 9c78093bf412e4fa2a8687225d213d55b94c8525
source_file="$workspace/source/research/math-fleet/workers/w9061631/research/finite-1e20/token-safe/weighted-1e20.lean"
test "$(git -C "$workspace/source" rev-parse HEAD)" = 800da3b5a4bc53f2d67beb7ceb02f1e356844507
test "$(git hash-object "$source_file")" = "$child_blob"
echo "55088421c919b932fe157bb891d887737c820253095b3c323fe3927c978a015b  $source_file" | sha256sum -c -
test "$(wc -c < "$source_file")" -eq 310352
test "$(wc -c < "$source_file")" -le 524288
cp "$source_file" "$child"
git add "$child"
EXPECTED_TREE=$(git write-tree)
export GIT_AUTHOR_NAME='Math fleet verification' GIT_COMMITTER_NAME='Math fleet verification'
export GIT_AUTHOR_EMAIL='math-fleet@localhost' GIT_COMMITTER_EMAIL='math-fleet@localhost'
export GIT_AUTHOR_DATE='2026-12-08T21:10:00Z' GIT_COMMITTER_DATE='2026-12-08T21:10:00Z'
PROOF_COMMIT=$(git commit-tree "$EXPECTED_TREE" -p HEAD -m 'Verify the site-sized all-input 10^20 108-fold weighted divisor theorem')
git checkout --detach "$PROOF_COMMIT"
test "$(git rev-parse HEAD)" = "$PROOF_COMMIT"
git rev-parse HEAD HEAD^ HEAD^{tree} | tee "$result/private-commit-tree.txt"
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

  if [[ "$rc" != 0 && "$label" == h1 ]]; then
    diag_rc=0
    cp "$file" "$formal/CandidateFirstDiagnostics.lean"
    (cd "$formal" && timeout 600 lake env lean -DmaxErrors=12 --json CandidateFirstDiagnostics.lean) >"$result/h1-first-native-messages.jsonl" 2>"$result/h1-first-native-stderr.log" || diag_rc=$?
    printf '%d\n' "$diag_rc" >"$result/h1-first-native-exit.txt"
    head -c 40000 "$result/h1-first-native-messages.jsonl"
  fi
  if [[ "$rc" != 0 ]]; then status=1; continue; fi
  python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); assert d["ok"] and d["verdict"]=="accepted" and d["file"]==sys.argv[2] and not d["errors"] and (not sys.argv[2].startswith("proofs/") or d["theorem"]=="OMA.solution"), d' "$result/$label-verdict.json" "$file" || status=1
done
# Compile the distinct structural module after both untouched stock decisions.
ordered="$workspace/source/research/math-fleet/workers/w9061631/research/weighted-equivalence/OrderedPrimeDenominators.lean"
test "$(git hash-object "$ordered")" = 4d02f5e81241416ac9ba427c3f3cd2ad5137a6e9
cp "$ordered" "$formal/OrderedPrimeDenominators.lean"
ordered_rc=0
(cd "$formal" && lake env lean -j2 -DwarningAsError=true -o OrderedPrimeDenominators.olean OrderedPrimeDenominators.lean) > "$result/ordered-stdout.log" 2> "$result/ordered-stderr.log" || ordered_rc=$?
printf '%d\n' "$ordered_rc" > "$result/ordered-exit.txt"
cat "$result/ordered-stdout.log" "$result/ordered-stderr.log"
if [[ "$ordered_rc" == 0 ]]; then
  (cd "$formal" && cat > OrderedRatioAudit.lean <<'LEAN'
import OrderedPrimeDenominators
#print axioms SierpinskiOrderedEgyptian.largest_denominator
#print axioms SierpinskiOrderedEgyptian.ordered_iff
#print axioms SierpinskiOrderedEgyptian.ordered_iff_divisor_pair
#print axioms SierpinskiOrderedEgyptian.sharp_middle_gap
#print axioms SierpinskiOrderedEgyptian.sharp_middle_gap_equality
LEAN
    export LEAN_PATH=".:$(lake env bash -c 'echo "$LEAN_PATH"')"
    lean -j2 -DwarningAsError=true OrderedRatioAudit.lean
  ) > "$result/ordered-axioms.log" 2>&1 || status=1
  cat "$result/ordered-axioms.log"
else
  status=1
fi
exit "$status"
