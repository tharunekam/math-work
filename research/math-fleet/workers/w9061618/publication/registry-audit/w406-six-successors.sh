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
parents=(
  'reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean'
  'reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean'
  'reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.lean'
  'proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.lean'
)
files=(
  'proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.lean'
  'proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.lean'
  'proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean'
  'reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean'
  'proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.lean'
  'proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H4.lean'
)
for file in "${parents[@]}"; do cp "$root/harness/research/math-fleet/workers/w9061618/publication/reproducible-forks/w406-source-style/$file" "$file"; done
git add -- "${parents[@]}"
test "$(git write-tree)" = "$STYLE_TREE"
git -c user.name=Native -c user.email=actions@users.noreply.github.com commit --quiet -m "Restore exact staged four-file parent tree"
parent_head="$(git rev-parse HEAD)"
for file in "${files[@]}"; do cp "$root/harness/research/math-fleet/workers/w9061618/publication/reproducible-forks/w406-after-h1/$file" "$file"; done
git add -- "${files[@]}"
test "$(git write-tree)" = "$SIX_TREE"
git -c user.name=Native -c user.email=actions@users.noreply.github.com commit --quiet -m "Stage exact six successor sources"
test -z "$(git status --porcelain)"
git diff --no-renames --name-status "$parent_head" HEAD | sort >"$out/diff.txt"
diff -u --strip-trailing-cr <(printf 'A\t%s\n' "${files[@]}" | sort) "$out/diff.txt"
git rev-parse HEAD HEAD^ HEAD^^ HEAD^{tree} HEAD^^{tree} >"$out/commits.txt"
test "$(git hash-object 'proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.lean')" = f8b6edf5e8da1d1559df2f6697f44e7bba6dd29f
echo 'bfa43b60576763c9b6f5706eb67585c473f176615a4d0726f0b0854601275d77  proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.lean' | sha256sum -c -
test "$(git hash-object 'proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.lean')" = bd20ccbe1169fe0b0dfcaf4f0bfe851bffe46eb2
echo '08e2272578bfab19a626341820c1818144f9297fea9127d7d579d630a1b1aa4f  proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.lean' | sha256sum -c -
test "$(git hash-object 'proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean')" = adaac247d27e2300ced47725b0e2f6176e333242
echo 'd31cdf63e836b55a2f8c97c69225425f11ab09365cf561bdbef39e052f306fa8  proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean' | sha256sum -c -
test "$(git hash-object 'reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean')" = f6c9b88e8b0732ef475a72b2580ba16cff22650c
echo 'd340f3ddd938ddbdd4966ff940f9d604fd978740e67c5179cca834f0f7c6bc5e  reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean' | sha256sum -c -
test "$(git hash-object 'proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.lean')" = 1d2728e05e35d2d418c6eaf2b13d89c5f2156daa
echo 'fb5397ffb66a9c662d08d2a7517269441a271dc21b2f054a0487fa7a5ac74c57  proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.lean' | sha256sum -c -
test "$(git hash-object 'proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H4.lean')" = 6630bf1a7ae4d72f4b605687c808591288b80524
echo 'b705047627fc6a2d3e1513c447fd0cec0725797ececf83ed3cc93d18f526c5ce  proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H4.lean' | sha256sum -c -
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
  'OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1'
  'OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1'
  'OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1'
  'OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1'
  'OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1'
  'OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1'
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
