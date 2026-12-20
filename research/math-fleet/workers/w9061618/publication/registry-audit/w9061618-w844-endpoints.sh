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
test "$(git hash-object 'reductions/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.lean')" = 1f55277f63deb7338ca87b396d3861d9edc8fc45
files=(
  'reductions/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H3.R1.lean'
  'reductions/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.lean'
  'proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H3.R1.H1.lean'
  'proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.lean'
  'proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H3.R1.H4.lean'
  'proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H1.lean'
  'proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H2.lean'
  'proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H4.lean'
)
git diff --no-renames --name-status "$BASE" HEAD | sort >"$out/diff.txt"
diff -u --strip-trailing-cr <(printf 'A\t%s\n' "${files[@]}" | sort) "$out/diff.txt"
git rev-parse HEAD HEAD^ HEAD^{tree} >"$out/commits.txt"
git ls-tree -r HEAD -- tools >"$out/stock-tools.txt"
test "$(git hash-object 'reductions/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H3.R1.lean')" = 188f65983b96db3613317e80dfa6f26ff10e2e20
echo '9b92c6f9d5b6bfb001678aed51f537c02e788ffd626c576e23bf1a0b8767b976  reductions/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H3.R1.lean' | sha256sum -c -
test "$(git hash-object 'reductions/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.lean')" = 58259404c898148cc8ff9c4b7ca1b8c72705f553
echo 'd189335ecb6a956888d76a54a6328f8911e12038f76adcc40a213ae41d643cdb  reductions/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.lean' | sha256sum -c -
test "$(git hash-object 'proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H3.R1.H1.lean')" = baacfd337d444d751496859f965d829c85869451
echo '3bb2a156fe1cc4e206c4fc1ddce4bf6bddd3ccaf910f283ed776299d7fd88254  proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H3.R1.H1.lean' | sha256sum -c -
test "$(git hash-object 'proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.lean')" = 330d84005416d4db45285ae349769d90823451e1
echo 'f1bc507cbd27f95066943e49d62cef0194ef700b95451b3ada19f008e36b3cd8  proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.lean' | sha256sum -c -
test "$(git hash-object 'proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H3.R1.H4.lean')" = 3004e52a88837a871e94acc65052ff95fc0b25d3
echo 'f2eedf46a45b16e9610c847c7b96abb9bbaed43490055abb5c661019f171af7e  proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H3.R1.H4.lean' | sha256sum -c -
test "$(git hash-object 'proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H1.lean')" = e117f5088d11e05d6ac2e71af441a50d09cb13ea
echo '4c0e650650e3847f9175d96095dec78cb882c94cb37bc224c143f6b08497da66  proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H1.lean' | sha256sum -c -
test "$(git hash-object 'proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H2.lean')" = 13d73c71e21e2dc5b86b277493dec009f6537b7a
echo 'dfbe02f913bd97a8f4264585eb92027bba896ec0929ecda753bd8433f7339e52  proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H2.lean' | sha256sum -c -
test "$(git hash-object 'proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H4.lean')" = ad3a08946cbeccd0b425b9ebad9706a41d481f96
echo '7a382918ec79917a3d617c46c131352a7dd4ca2737d4d347df1cd47977afd9ad  proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H4.lean' | sha256sum -c -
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
  'OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1'
  'OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1'
  'OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1'
  'OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1'
  'OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1'
  'OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1'
  'OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1'
  'OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1'
)
cd "$canonical"
git config user.name "Native phase replay"
git config user.email "replay@localhost"
git checkout -q --detach "$BASE"
final=0
for i in "${!files[@]}"; do
  cd "$canonical"
  if [[ "$i" = 2 ]]; then
    [[ "$final" = 0 ]] || { echo 'An endpoint reduction failed'; exit 1; }
    for k in 0 1; do
      git show "$CANDIDATE:${files[$k]}" > "${files[$k]}"
      git add -f -- "${files[$k]}"
    done
    git commit -q -m "Stock-accepted independent endpoint reductions"
    git rev-parse HEAD > "$out/proof-tip"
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
  rm -f -- "$file"
done
exit "$final"
