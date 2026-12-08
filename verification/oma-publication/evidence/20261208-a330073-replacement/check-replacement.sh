#!/usr/bin/env bash
set -euo pipefail
export OMA_CHECK_GIT_SOURCE=1 PYTHONUTF8=1
workspace=$PWD
canonical=$workspace/canonical
formal=$workspace/formal
result=$workspace/result
target=proofs/oeis-a330073.R1.H1.R1.H1.lean
module=OMAReductions.R_oeis_a330073_R1_H1_R1
mkdir -p "$result"
test "$(git -C "$formal" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$formal/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
cd "$canonical"
python3 -I "$workspace/harness/research/math-fleet/workers/w9061628/verification/replay.py" reductions/oeis-a330073.R1.H1.R1.lean "$workspace/harness/research/math-fleet/workers/w9061628/verification/affine-certificates.json" | tee "$result/affine-replay.txt"
test "$(git rev-parse HEAD)" = "$PROOF_COMMIT"
test "$(git rev-parse HEAD^)" = "$BASE"
test -z "$(git status --porcelain)"
git diff --no-renames --name-status "$BASE" "$PROOF_COMMIT" > "$result/changed-files.txt"
diff -u <(printf 'M\t%s\n' "$target") "$result/changed-files.txt"
test "$(git rev-parse "$BASE:$target")" = 5e6b06466082141b066d2cdaec44a37a19325fe3
test "$(git rev-parse "$PROOF_COMMIT:$target")" = 4d9621b2afa70d63667e1005b064896fa78e84b9
git show "$BASE:$target" > "$result/incumbent.lean"
python3 -I tools/prooflen.py "$result/incumbent.lean" "$target" | tee "$result/replacement-length.txt"
grep -Fx 'shorter 2072 91066' "$result/replacement-length.txt"
test "$(git hash-object reductions/oeis-a330073.R1.H1.R1.lean)" = 43b3d2c2dbbcd0565732d1d94a3d2a3466439379
printf '%s  %s\n' c7ed0d72bacc81668efa2a2331a8be935aede6337a9ce831e16a3c37dc3cd4b4 "$target" | sha256sum -c - | tee "$result/source-sha256.txt"
git rev-parse HEAD HEAD^ HEAD^{tree} > "$result/commits.txt"
git ls-tree -r HEAD -- tools > "$result/checker-tree.txt"
(cd "$formal" && lean --version) | tee "$result/lean-version.txt"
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
printf 'OMA_CHECK_GIT_SOURCE=1 OMA_FC=%q bash tools/check.sh %q %q\n' "$formal" "$target" "$result/verdict.json" > "$result/command.txt"
rc=0
OMA_FC="$formal" bash tools/check.sh "$target" "$result/verdict.json" > "$result/stdout.log" 2> "$result/stderr.log" || rc=$?
printf '%d\n' "$rc" > "$result/exit.txt"
cat "$result/stdout.log" "$result/stderr.log"
test -s "$result/verdict.json" && cat "$result/verdict.json"
test "$rc" = 0
python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); assert d["ok"] and d["verdict"]=="accepted" and d["file"]==sys.argv[2] and not d["errors"], d' "$result/verdict.json" "$target"
