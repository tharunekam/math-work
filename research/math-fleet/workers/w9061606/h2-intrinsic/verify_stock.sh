#!/usr/bin/env bash
# Run from the worker checkout's parent, alongside canonical and formal.
set -euo pipefail
root="$PWD"
worker="$root/harness/research/math-fleet/workers/w9061606"
packet="$worker/h2-intrinsic"
out="$root/results"
mkdir -p "$out"
export OMA_FC="$root/formal"
cd "$root/canonical"
python3 -I "$packet/stage.py" "$worker" "$out"
export OMA_CHECK_GIT_SOURCE=1
lean --version | tee "$out/lean-version.txt"
grep -Fq '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' "$out/lean-version.txt"
id=Erdos1191.erdos_1191.parts.i.R2.H1.R3.H1.R1.H2.R1
for file in "reductions/$id.lean" "proofs/$id.H1.lean"; do
  name="${file%%/*}"
  dir="$out/$name"
  mkdir -p "$dir"
  printf 'OMA_CHECK_GIT_SOURCE=1 OMA_FC=%q bash -x tools/check.sh %q %q\n' "$OMA_FC" "$file" "$dir/verdict.json" >"$dir/command.txt"
  code=0
  BASH_XTRACEFD=3 bash -x tools/check.sh "$file" "$dir/verdict.json" 3>"$dir/trace" >"$dir/stdout" 2>"$dir/stderr" || code=$?
  printf '%s\n' "$code" >"$dir/exit-code"
  cat "$dir/stdout" "$dir/stderr"
  if [[ -s "$dir/verdict.json" ]]; then cat "$dir/verdict.json"; fi
  if ((code != 0)); then exit "$code"; fi
  python3 -I "$packet/inspect_verdict.py" "$dir/verdict.json" "$file"
done
test -z "$(git status --porcelain)"
