#!/usr/bin/env bash
set -euo pipefail
export OMA_CHECK_GIT_SOURCE=1 PYTHONUTF8=1
root=$PWD
out=$root/result
formal=$root/formal
canonical=$root/canonical
mkdir -p "$out"
p='reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean'
one='proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.lean'
two='proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H4.lean'
module='OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1'
cd "$canonical"
test "$(git rev-parse HEAD)" = "$CANDIDATE"
test "$(git rev-parse HEAD^)" = "$BASE"
test "$(git rev-parse HEAD^{tree})" = "$EXPECTED_TREE"
test "$(git ls-remote https://github.com/tharunekam/open-math-agents.git refs/heads/batch/w406-erdos1052-50488-sibling-certificates | cut -f1)" = "$CANDIDATE"
test -z "$(git status --porcelain)"
test "$(git hash-object "$p")" = a85f570615805b4f734d39b1c2969d3d8f81d114
test "$(git hash-object "$one")" = 049dd83f2080dd07546aec48ba77b7259a2de43b
test "$(git hash-object "$two")" = bb6e3f84d4eed5d40d76adc8046c7027f6a8ed78
git diff --no-renames --name-status "$BASE" HEAD | sort >"$out/diff.txt"
diff -u <(printf 'A\t%s\n' "$one" "$two" | sort) "$out/diff.txt"
git rev-parse HEAD HEAD^ HEAD^{tree} >"$out/commits.txt"
git ls-tree -r HEAD -- tools >"$out/stock-tools.txt"
sha256sum "$p" "$one" "$two" >"$out/source-digests.txt"
echo '74b7a2a2d1067c73b98a76b37575b2b42bd175c779c04d5f9e07c951598f5647  '"$one" | sha256sum -c -
echo 'eb9dbe3b31e002b5fc63f9c20fe5e74fcefe20a34fe93c62f39326cb397ba58a  '"$two" | sha256sum -c -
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
lean --run "$canonical/tools/oma_stage.lean" "$canonical" "$module" --git >"$out/stage.log" 2>&1
lake build "$module" >"$out/build.log" 2>&1 || { cat "$out/build.log"; exit 1; }
cd "$canonical"
final=0
for suffix in H3 H4; do
  if [[ "$suffix" == H3 ]]; then f=$one; else f=$two; fi
  printf 'OMA_CHECK_GIT_SOURCE=1 OMA_FC=%q bash tools/check.sh %q %q\n' "$formal" "$f" "$out/$suffix.json" | tee "$out/$suffix.command"
  rc=0
  OMA_FC="$formal" bash tools/check.sh "$f" "$out/$suffix.json" >"$out/$suffix.stdout" 2>"$out/$suffix.stderr" || rc=$?
  echo "$rc" >"$out/$suffix.exit"
  cat "$out/$suffix.stdout" "$out/$suffix.stderr"
  if [[ "$rc" != 0 ]]; then final=1; continue; fi
  cat "$out/$suffix.json"
  python3 -I -c 'import json,sys; v=json.load(open(sys.argv[1])); assert v["ok"] and v["verdict"]=="accepted" and v["file"]==sys.argv[2] and v["theorem"]=="OMA.solution" and not v["errors"] and v["target"].endswith("."+sys.argv[3]),v' "$out/$suffix.json" "$f" "$suffix" || final=1
done
exit "$final"
