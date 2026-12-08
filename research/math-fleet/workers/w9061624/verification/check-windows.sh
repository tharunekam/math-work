#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 PYTHONUTF8=1
workspace=$PWD
canonical=$workspace/canonical
formal=$workspace/formal
result=$workspace/result
file=proofs/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R2.H2.lean
module=OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R2
mkdir -p "$result"
test "$(command -v timeout)" = /usr/bin/timeout
test "$(python3 -I -c 'import os; print(os.name)')" = posix
test "$(git -C "$formal" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$formal/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
cd "$canonical"
test "$(git rev-parse HEAD)" = "$PROOF_COMMIT"
test "$(git rev-parse HEAD^)" = "$BASE"
test "$(git diff --name-status "$BASE" "$PROOF_COMMIT")" = "$(printf 'A\t%s' "$file")"
test -z "$(git status --porcelain)"
test "$(git hash-object "$file")" = 7fc697eb378eb7fc81eeef823261c8747ff0a606
test "$(git hash-object "reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R2.lean")" = 4ba823558859560ac5ebbd104eeb82b2b038e402
test "$(git hash-object "reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.lean")" = 0554d225fabe44df0201372760b1c0de36717496
printf '92ea983e30eec839de0afa5b639f53af6632eebf199dcffcd9dd229da6630442  %s\n' "$file" | sha256sum -c -
git rev-parse HEAD HEAD^ > "$result/commits.txt"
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

(cd "$formal" && lean --run "$canonical/tools/oma_stage.lean" "$canonical" "$module" && lake build "$module") > "$result/prerequisite-build.log" 2>&1 || {
  tail -100 "$result/prerequisite-build.log"
  exit 2
}
printf 'OMA_FC=%q bash tools/check.sh %q %q\n' "$formal" "$file" "$result/verdict.json" > "$result/command.txt"
date -u +%FT%TZ > "$result/started.txt"
rc=0
OMA_FC="$formal" bash tools/check.sh "$file" "$result/verdict.json" > "$result/stdout.log" 2> "$result/stderr.log" || rc=$?
date -u +%FT%TZ > "$result/finished.txt"
printf '%d\n' "$rc" > "$result/exit-code.txt"
cat "$result/stdout.log" "$result/stderr.log"
if test -f "$result/verdict.json"; then cat "$result/verdict.json"; fi
test "$rc" -eq 0
python3 -I - "$result/verdict.json" "$file" "$module" <<'PY'
import json
import sys
from pathlib import Path
path, filename, module = sys.argv[1:]
verdict = json.loads(Path(path).read_bytes())
assert verdict["ok"] and verdict["verdict"] == "accepted", verdict
assert (verdict["file"], verdict["theorem"], verdict["imports"]) == (filename, "OMA.solution", module), verdict
PY
