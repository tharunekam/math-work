#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 OMA_CHECK_GIT_SOURCE=1 PYTHONUTF8=1
workspace=$PWD
canonical=$workspace/canonical
formal=$workspace/formal
result=$workspace/result
reduction=reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R1.lean
child=proofs/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R1.H1.lean
parent=reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.lean
module=OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2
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
diff -u --strip-trailing-cr <(printf 'A\t%s\n' "$child" "$reduction" | sort) "$result/changed-files.txt"
test -z "$(git status --porcelain)"
test "$(git rev-parse HEAD^{tree})" = "$EXPECTED_TREE"
test "$(git hash-object "$reduction")" = 0157684385578417e6d6891a8e007ca78f0be708
test "$(git hash-object "$child")" = 8648102f103119f237ff08ae7c6307e25a97f736
test "$(git hash-object "$parent")" = 2150a04f5e8de94335121fa6b1e97b2f2e2515d3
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
# Compile the exact accepted H1 bytes and the separate derived theorems together.
# The official two-file verdicts above remain separate from the research-module run.
test "$status" = 0
module_file="$formal/SierpinskiFiniteConsequences.lean"
cat "$canonical/$child" "$workspace/harness/research/math-fleet/workers/w9061618/publication/sierpinski-finite-1e17/site-sized-108-fold/SierpinskiFiniteConsequences.inc.lean" > "$module_file"
sha256sum "$module_file" > "$result/consequences-source.sha256"
printf 'lake env lean -j2 -DElab.async=false --json SierpinskiFiniteConsequences.lean\n' > "$result/consequences-command.txt"
rc=0
(cd "$formal" && lake env lean -j2 -DElab.async=false --json SierpinskiFiniteConsequences.lean) > "$result/consequences-stdout.log" 2> "$result/consequences-stderr.log" || rc=$?
echo "$rc" > "$result/consequences-exit.txt"
cat "$result/consequences-stdout.log" "$result/consequences-stderr.log"
test "$rc" = 0
python3 -I - "$result/consequences-stdout.log" <<'PY'
import json, pathlib, re, sys
rows = [json.loads(line) for line in pathlib.Path(sys.argv[1]).read_text(encoding="utf-8").splitlines() if line.strip()]
names = ("weighted_multiples", "arbitrarily_large_masked_hits", "from_factor_count", "composites_through_square", "composites_through_34", "counterexample_through_34_is_prime", "prime_factors_of_counterexample")
for name in names:
    qualified = "SierpinskiFiniteConsequences."+name
    matches = [r["data"] for r in rows if qualified+"'" in r.get("data","") and "axiom" in r["data"]]
    assert len(matches) == 1, (qualified, matches)
    text = matches[0]
    if "does not depend on any axioms" not in text:
        deps = re.search(r"depends on axioms: \[(.*?)\]", text)
        assert deps and set(deps[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"}, text
    print(text)
PY

