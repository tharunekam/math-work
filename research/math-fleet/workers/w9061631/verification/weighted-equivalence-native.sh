#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 PYTHONUTF8=1
workspace="$PWD"
canonical="$workspace/canonical"
formal="$workspace/formal"
result="$workspace/result"
src="$workspace/source/research/math-fleet/workers/w9061631/research/weighted-equivalence"
parent='reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.lean'
module='OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2'
mkdir -p "$result"
test "$(git -C "$workspace/source" rev-parse HEAD)" = f41827157af424131c04b8b914b27df100656980
test "$(git -C "$canonical" rev-parse HEAD)" = c08c06b45dc01e7d7caf5bfc0a36e8e73b5e9d88
test "$(git -C "$formal" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$formal/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
test "$(git hash-object "$canonical/$parent")" = 2150a04f5e8de94335121fa6b1e97b2f2e2515d3
test "$(git hash-object "$src/WeightedFromEgyptian.lean")" = fa063e5b106f339ecaccb7646c50c67f031572dd
test "$(git hash-object "$src/RegisteredComposite.lean")" = 8d4a076d526e0def59523054ed2414c202be9f4e
sha256sum "$src"/*.lean "$canonical/$parent" > "$result/source-sha256.txt"
(cd "$formal" && lean --version) | tee "$result/version.txt"
grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 "$result/version.txt"
cp "$src"/*.lean "$formal/"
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

runmod() {
  local name="$1" rc=0
  printf 'lake env lean -DwarningAsError=true -o .lake/build/lib/lean/%s.olean %s.lean\n' "$name" "$name" >"$result/$name-command.txt"
  (cd "$formal" && lake env lean -DwarningAsError=true -o ".lake/build/lib/lean/$name.olean" "$name.lean") >"$result/$name.stdout" 2>"$result/$name.stderr" || rc=$?
  printf '%d\n' "$rc" >"$result/$name-exit.txt"
  cat "$result/$name.stdout" "$result/$name.stderr"
  return "$rc"
}
runmod WeightedFromEgyptian
warm "$module" canonical-parent
runmod RegisteredComposite
cat >"$formal/AuditWeightedBridge.lean" <<'LEAN'
import RegisteredComposite
#print axioms SierpinskiEgyptianWeighted.scale
#print axioms SierpinskiEgyptianWeighted.from_sorted_identity
#print axioms SierpinskiEgyptianWeighted.weighted_of_decomposition
#print axioms SierpinskiEgyptianWeighted.decomposition_iff_weighted
#print axioms SierpinskiEgyptianWeighted.small_prime_decomposition
#print axioms SierpinskiEgyptianWeighted.composite_through_seventeen
#print axioms SierpinskiEgyptianWeighted.registered_composite
LEAN
runmod AuditWeightedBridge
if grep -Eq 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' "$result/AuditWeightedBridge.stdout"; then exit 1; fi
