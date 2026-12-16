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
test "$(git rev-parse HEAD~4)" = "$BASE"
test "$(git rev-parse HEAD^{tree})" = "$EXPECTED_TREE"
test -z "$(git status --porcelain)"
test "$(git hash-object 'reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean')" = a85f570615805b4f734d39b1c2969d3d8f81d114
files=(
  'reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean'
  'reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean'
  'reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.lean'
  'proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.lean'
)
for file in "${files[@]}"; do
  cp "$root/harness/research/math-fleet/workers/w9061618/publication/reproducible-forks/w406-source-style/$file" "$file"
done
git add -- "${files[@]}"
test "$(git write-tree)" = "$STYLE_TREE"
git -c user.name="Native proof check" -c user.email="actions@users.noreply.github.com" commit --quiet -m "Apply the four source-only Lean style revisions"
test "$(git rev-parse HEAD^{tree})" = "$STYLE_TREE"
test -z "$(git status --porcelain)"
git diff --no-renames --name-status "$BASE" HEAD | sort >"$out/diff.txt"
diff -u --strip-trailing-cr <(printf 'A\t%s\n' "${files[@]}" | sort) "$out/diff.txt"
git rev-parse HEAD HEAD^ HEAD~2 HEAD~3 HEAD~4 HEAD~5 HEAD^{tree} >"$out/commits.txt"
git ls-tree -r HEAD -- tools >"$out/stock-tools.txt"
test "$(git hash-object 'reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean')" = 83acf983b3e04f66bfe5ec84990bef2e509ceb37
echo '43b87b0772c80346bd0e02d37824616acd059b6a7f9a7c4c391b8022e22a1631  reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean' | sha256sum -c -
test "$(git hash-object 'reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean')" = 036a931a7c31510833fc55f4ac15a7d398927fcb
echo '1c9d9f4932784037786c539727c20ec605bdec7d6281ab00bc39c999ca93e4f1  reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean' | sha256sum -c -
test "$(git hash-object 'reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.lean')" = d104bff24b8684e6b5344174f1fa2290ca6775ef
echo '946fe67393e0487f083f0dad3bb47b72139247305d9ac8669ef2898e26badb5f  reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.lean' | sha256sum -c -
test "$(git hash-object 'proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.lean')" = af73c91b745c87606e993b761dea032d8a11ce73
echo '3c888480e77a92c7817d029ac334e57bdd58be6e68f2c5a64d209ac97bc8bc2a  proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.lean' | sha256sum -c -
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
  'OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1'
  'OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1'
)
final=0
for i in "${!files[@]}"; do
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
  python3 -I -c 'import json,sys; v=json.load(open(sys.argv[1])); assert v["ok"] and v["verdict"]=="accepted" and v["file"]==sys.argv[2] and "warning:" not in v["log"] and not v["errors"] and (not sys.argv[2].startswith("proofs/") or v["theorem"]=="OMA.solution"), v' "$out/$i.json" "$file" || final=1
done
exit "$final"
