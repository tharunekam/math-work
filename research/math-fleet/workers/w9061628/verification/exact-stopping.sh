#!/usr/bin/env bash
set -euo pipefail
workspace=$PWD
canonical=$workspace/canonical
formal=$workspace/formal
result=$workspace/result
mkdir -p "$result"
test "$(git -C "$canonical" rev-parse HEAD)" = "$BASE"
test "$(git -C "$formal" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$formal/.lake/packages/mathlib" rev-parse HEAD)" = "$MATHLIB"
module=OMAStatements.S_oeis_a330073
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

cd "$formal"
lean --version | tee "$result/lean-version.txt"
cp "$workspace/harness/research/math-fleet/workers/w9061628/research/ExactFirstDescent.lean" ExactFirstDescent.lean
sha256sum ExactFirstDescent.lean > "$result/source-sha256.txt"
lake env lean -DwarningAsError=true -o ExactFirstDescent.olean ExactFirstDescent.lean > "$result/stdout.log" 2> "$result/stderr.log" || {
  cat "$result/stdout.log" "$result/stderr.log"
  exit 1
}
cat > FirstDescentAxioms.lean <<'LEAN'
import ExactFirstDescent
#print axioms A330073.FirstDescent.seven_exact
#print axioms A330073.FirstDescent.nine_exact
#print axioms A330073.FirstDescent.class_counts
#print axioms A330073.FirstDescent.covered
#print axioms A330073.FirstDescent.first_descent
#print axioms A330073.FirstDescent.sharp_contraction
#print axioms A330073.FirstDescent.equality_witness
LEAN
export LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD:$(lake env printenv LEAN_PATH)"
lean FirstDescentAxioms.lean | tee "$result/axioms.txt"
python3 -I - "$result/axioms.txt" <<'PY'
import pathlib, re, sys
text = pathlib.Path(sys.argv[1]).read_text()
for name in ["seven_exact", "nine_exact", "class_counts", "covered", "first_descent", "sharp_contraction", "equality_witness"]:
    lines = [line for line in text.splitlines() if f"'A330073.FirstDescent.{name}'" in line]
    assert len(lines) == 1, (name, text)
    line = lines[0]
    if "does not depend on any axioms" in line:
        continue
    match = re.search(r"depends on axioms: \[(.*?)\]", line)
    assert match and set(map(str.strip, match[1].split(","))) <= {"propext", "Classical.choice", "Quot.sound"}, line
PY
printf '0\n' > "$result/exit.txt"
