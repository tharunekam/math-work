# Reproducing the H2 sign certificates

The canonical target is `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2`. Its parent is the reduction from upstream PR 168678, Git blob `f67bebbb89b4de94b4caa68a1aabf0163098b3e3`. The split enumerates the values of `g 13 14 15` and `g 1 2 3` in false/false, false/true, true/false, true/true order. Each case proves the original disjunction of joined chains under those two extra literals.

The original geometry is W134's unchanged `cert/geometric_cnf.py`. Running it emits 1,040 variables and 35,751 clauses, with SHA-256 `d52b3de6cf32dc02f811609e834ce59ee5d7edfe7420408066fc5ad246bedc21`. The proof encoder borrows W93's verified geometric lemmas and W129's explicitly checked RUP table format. All four leaves use CaDiCaL seed 0. Cases 1, 3 and 4 rename variables with Python permutation seeds 3, 4 and 3.

Use Python 3.12, CaDiCaL 2.1.2 at `3ff42f04384489916f017acd6d5e7cbfa7257be7`, and `lrat-check` from `marijnheule/drat-trim` at `2e3b2dc0ecf938addbd779d42877b6ed69d9a985`. Set `SOLVER` and `LRAT_CHECK` to the absolute paths of those binaries, `OMA` to an upstream checkout containing canonical commit `5dbb5723aa7b8526f006d3357afc53ffe3bee51d`, and `MATH_WORK` to a math-work clone containing W93's commit `5b129c32c8e799a8a593bcc2776c166214b89fe9`. Run these commands from this worker folder.

```bash
set -eu
build=$(mktemp -d)
target='Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2'
parent=${target%.*}
old="${parent}.H3"
git -C "$MATH_WORK" show "5b129c32c8e799a8a593bcc2776c166214b89fe9:research/math-fleet/workers/w93/proofs/$old.lean" >"$build/Reference.lean"
git -C "$OMA" show "5dbb5723aa7b8526f006d3357afc53ffe3bee51d:reductions/$parent.lean" >"$build/$parent.lean"
test "$(git hash-object "$build/Reference.lean")" = a98d515f88361fc107d8488eb18a7c17e8300038
test "$(git hash-object "$build/$parent.lean")" = f67bebbb89b4de94b4caa68a1aabf0163098b3e3
python3 split/cases.py reduction "$build/$parent.lean" "$build/reductions"
cmp "$build/reductions/$target.R1.lean" "split/ready/reductions/$target.R1.lean"
for i in 1 2 3 4; do
    params=()
    case "$i" in
        1|4) params=(--permutation 3) ;;
        3) params=(--permutation 4) ;;
    esac
    python3 split/cases.py certify "$i" --seed 0 "${params[@]}" \
        --solver "$SOLVER" --checker "$LRAT_CHECK" --reference "$build/Reference.lean" --output "$build/cases"
    cmp "$build/cases/H$i/$target.R1.H$i.lean" "split/ready/proofs/$target.R1.H$i.lean"
done
python3 cert/geometric_cnf.py >"$build/original.cnf"
mkdir -p split/build
python3 split/audit_ready.py "$LRAT_CHECK" "$build/original.cnf" "$build/independent.json" --parent "$build/$parent.lean"
cmp "$build/independent.json" split/independent-source-audit.json || \
    python3 - "$build/independent.json" split/independent-source-audit.json <<'PY'
# Different machines can report a different elapsed time in lrat-check stdout.
import json, sys
def stable(path):
    with open(path) as source:
        result = json.load(source)
    for leaf in result["four_exact_leaves"]:
        output = leaf["checker_stdout"].splitlines()
        assert "c VERIFIED" in output
        leaf["checker_stdout"] = [line for line in output if not line.startswith("c verification time")]
    return result
assert stable(sys.argv[1]) == stable(sys.argv[2])
PY
```

The source readback reconstructs original-coordinate DIMACS clauses and explicit positive antecedents from the Lean numerals. It separately checks that the four Lean propositions add exactly the enumerated signs. Kernel verification uses the verbatim upstream `tools/check.sh` inside the pinned Lean 4.33.1/Mathlib environment. Its five jobs are attached to [the original verification run](https://github.com/tharunekam/math-work/actions/runs/47511584673).
