#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 OMA_CHECK_GIT_SOURCE=1 PYTHONUTF8=1
root=$PWD
out=$root/result
formal=$root/formal
canonical=$root/canonical
mkdir -p "$out"
cd "$canonical"
test "$(git rev-parse HEAD)" = "$CANDIDATE"
test "$(git rev-parse HEAD^)" = "$BASE"
test "$(git rev-parse HEAD^{tree})" = "$EXPECTED_TREE"
test -z "$(git status --porcelain)"
test "$(git hash-object 'reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean')" = a85f570615805b4f734d39b1c2969d3d8f81d114
files=(
  'reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean'
  'proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.lean'
  'proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.lean'
)
git diff --no-renames --name-status "$BASE" HEAD | sort >"$out/diff.txt"
diff -u --strip-trailing-cr <(printf 'A\t%s\n' "${files[@]}" | sort) "$out/diff.txt"
git rev-parse HEAD HEAD^ HEAD^{tree} >"$out/commits.txt"
git ls-tree -r HEAD -- tools >"$out/stock-tools.txt"
test "$(git hash-object 'reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean')" = 1ce2e027d15076584ddcfa6f388426afd6daffd3
echo '78dcd5b35fe3022a4f1dea33ae691b3ca3e476079c5d5e630e8f6123f9052bb1  reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean' | sha256sum -c -
test "$(git hash-object 'proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.lean')" = 24f15447a7c5f1482f8f9a791a2ef76b6a321cf5
echo '92f51e606abfeb53726f8cf9ba435a85e793302ac55022eff7e0a56a903b90c4  proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.lean' | sha256sum -c -
test "$(git hash-object 'proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.lean')" = 7ec258cbbb6889bf59879ea0e543fabd9c36b496
echo '593c2c8bdb1a9e76a495628e329e260b3e16cfab10af307c703922f712f621fb  proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.lean' | sha256sum -c -
sha256sum "${files[@]}" >"$out/source-digests.txt"
cd "$formal"
test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "$MATHLIB"
lean --version >"$out/lean-version.txt"
grep -F "$LEAN_REV" "$out/lean-version.txt"
python3 -I - <<'PY'
from pathlib import Path
p=Path("lakefile.toml")
text=p.read_text()
with p.open("a") as f:
    for lib in ("OMAStatements","OMAReductions"):
        Path(lib).mkdir(exist_ok=True)
        if f'name = "{lib}"' not in text:
            f.write(f'\n[[lean_lib]]\nname = "{lib}"\nglobs = ["{lib}.+"]\n')
            f.write('leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
PY

modules=(
  'OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1'
  'OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1'
  'OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1'
)
# Match upstream batch_pr.sh. The reducer sees the unchanged canonical tip.
# The two proofs subsequently see exactly that one accepted reduction.
cd "$canonical"
git config user.name "Native phase replay"
git config user.email "replay@localhost"
git checkout -q --detach "$BASE"
proof_tip=""
final=0
for i in "${!files[@]}"; do
  cd "$canonical"
  if [[ "$i" = 1 ]]; then
    [[ -n "$proof_tip" ]] || { echo 'No accepted prime-47 parent'; exit 1; }
    git checkout -q --detach "$proof_tip"
  fi
  mkdir -p "$(dirname "${files[$i]}")"
  git show "$CANDIDATE:${files[$i]}" > "${files[$i]}"
  git rev-parse HEAD > "$out/$i-stage-tip"
  cd "$formal"
  module=${modules[$i]}
  file=${files[$i]}
  rc=0
  (lean --run "$canonical/tools/oma_stage.lean" "$canonical" "$module" --git && lake build "$module") >"$out/$i-ancestor.log" 2>&1 || rc=$?
  echo "$rc" >"$out/$i-ancestor.exit"
  if [[ "$rc" != 0 ]]; then cat "$out/$i-ancestor.log"; final=1; fi
  cd "$canonical"
  printf 'OMA_CHECK_GIT_SOURCE=1 OMA_FC=%q bash tools/check.sh %q %q\n' "$formal" "$file" "$out/$i.json" | tee "$out/$i.command"
  rc=0
  OMA_FC="$formal" bash tools/check.sh "$file" "$out/$i.json" >"$out/$i.stdout" 2>"$out/$i.stderr" || rc=$?
  echo "$rc" >"$out/$i.exit"
  cat "$out/$i.stdout" "$out/$i.stderr"
  if [[ "$rc" != 0 ]]; then final=1; continue; fi
  cat "$out/$i.json"
  python3 -I -c 'import json,sys; v=json.load(open(sys.argv[1])); assert v["ok"] and v["verdict"]=="accepted" and v["file"]==sys.argv[2] and not v["errors"] and (not sys.argv[2].startswith("proofs/") or v["theorem"]=="OMA.solution"), v' "$out/$i.json" "$file" || final=1
  if [[ "$i" = 0 && "$final" = 0 ]]; then
    git add -f -- "$file"
    git commit -q -m "Stock-accepted prime-47 reduction"
    proof_tip=$(git rev-parse HEAD)
  fi
  if [[ "$i" != 0 ]]; then rm -f -- "$file"; fi
done
exit "$final"
