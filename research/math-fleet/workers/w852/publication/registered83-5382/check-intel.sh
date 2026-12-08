#!/usr/bin/env bash
set -euo pipefail
export OMA_CHECK_GIT_SOURCE=1 PYTHONUTF8=1
workspace=$PWD
canonical=$workspace/canonical
formal=$workspace/formal
result=$workspace/result
files=(
  proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H1.lean
  proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R1.H2.R1.H1.R1.H1.lean
  proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R1.H2.R1.H2.R1.H1.lean
)
mkdir -p "$result"
timeout --version > "$result/timeout-version.txt"
test "$(python3 -I -c 'import os; print(os.name)')" = posix
test "$(git -C "$formal" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$formal/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
cd "$canonical"
test "$(git rev-parse HEAD)" = "$PROOF_COMMIT"
test "$(git rev-parse HEAD^)" = "$BASE"
git diff --no-renames --name-status "$BASE" "$PROOF_COMMIT" | sort > "$result/changed-files.txt"
diff -u <(printf 'A\t%s\n' "${files[@]}" | sort) "$result/changed-files.txt"
test -z "$(git status --porcelain)"
test "$(git rev-parse HEAD^{tree})" = f007d9d0d29d7a10bb073ec66d461c70f5ac5c7f
test "$(git hash-object proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H1.lean)" = 7a75136fe367a4d23a0124303bc026d5f68c5ab8
test "$(git rev-parse HEAD:reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.lean)" = 09d837f41b2f4b5e99e1b22879dfc12a6b1fcff3
printf '%s  %s\n' 968f4bafa0a2b75addb8871e2ddf361b160fd65df441307be1293a6b90ca2c42 proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H1.lean | sha256sum -c - | tee -a "$result/source-sha256.txt"
test "$(git hash-object proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R1.H2.R1.H1.R1.H1.lean)" = 2e5b45ed8fcbc28ac4290e4ca105cc068bd941c8
test "$(git rev-parse HEAD:reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R1.H2.R1.H1.R1.lean)" = 174247e7a9e74642ba0beffb177f0405303fa8b3
printf '%s  %s\n' c2f7f0578fb645f72b70418a56a4c63da9411c04ce1746d7d8e44ac998391d76 proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R1.H2.R1.H1.R1.H1.lean | sha256sum -c - | tee -a "$result/source-sha256.txt"
test "$(git hash-object proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R1.H2.R1.H2.R1.H1.lean)" = ca142b05e768f34ad03c538319ce06bba926d6eb
test "$(git rev-parse HEAD:reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R1.H2.R1.H2.R1.lean)" = c34e397d2de28c9673ef93893598cb6db8febf9f
printf '%s  %s\n' 26bcf34ecae813dce95ef9318befbab33dafc9f47b1104a498da87a373647127 proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R1.H2.R1.H2.R1.H1.lean | sha256sum -c - | tee -a "$result/source-sha256.txt"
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

(
  cd "$formal"
  lake build '+FormalConjectures.ErdosProblems.«1052»'
  for file in "${files[@]}"; do
    mod=$(awk 'NR==1 && $1=="import" && NF==2 {print $2}' "$canonical/$file")
    [[ "$mod" == OMAReductions.R_Erdos1052_* ]]
    lean --run "$canonical/tools/oma_stage.lean" "$canonical" "$mod" --git
    lake build "$mod"
  done
) >"$result/prerequisite-build.log" 2>&1 || { tail -100 "$result/prerequisite-build.log"; exit 2; }
status=0
for file in "${files[@]}"; do
  id=$(basename "$file" .lean)
  target_dir="$result/$id"
  mkdir -p "$target_dir"
  cp "$file" "$target_dir/submitted.lean"
  python3 -I tools/proof_checkout.py "$file" >"$target_dir/checkout.stdout" 2>"$target_dir/checkout.stderr" || { status=1; continue; }
  python3 -I tools/lint.py "$file" data/catalog.json >"$target_dir/lint.stdout" 2>"$target_dir/lint.stderr" || { status=1; continue; }
  printf 'OMA_CHECK_GIT_SOURCE=1 OMA_FC=%q bash tools/check.sh %q %q\n' "$formal" "$file" "$target_dir/verdict.json" >"$target_dir/checker-command.txt"
  rc=0
  OMA_FC="$formal" bash tools/check.sh "$file" "$target_dir/verdict.json" >"$target_dir/checker.stdout" 2>"$target_dir/checker.stderr" || rc=$?
  printf '%d\n' "$rc" >"$target_dir/checker.exit"
  cat "$target_dir/checker.stdout" "$target_dir/checker.stderr"
  if [[ $rc != 0 ]]; then status=1; continue; fi
  python3 -I - "$target_dir/verdict.json" "$file" <<'PY' || status=1
import json,sys
d=json.load(open(sys.argv[1]))
target=sys.argv[2].removeprefix("proofs/").removesuffix(".lean")
parent,h=target.rsplit(".",1)
assert d["file"]==sys.argv[2] and d["theorem"]=="OMA.solution"
assert d["target"]=="OMA.R_"+parent.replace(".","_")+"."+h
assert d["ok"] is True and d["errors"]==[] and d["verdict"]=="accepted"
print(json.dumps(d,ensure_ascii=False))
PY
done
exit "$status"
