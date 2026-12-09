#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$SIDON_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 PYTHONUTF8=1
root="$PWD"
export OMA_FC="$root/formal"
out="$root/result"
lean --version > "$out/lean-version.txt"
cd "$root/canonical"
git rev-parse HEAD > "$out/checked-base.txt"
for key in reduction h1; do
  if [[ "$key" == reduction ]]; then
    file=reductions/Erdos39.erdos_39.R3.H2.R1.lean
  else
    file=proofs/Erdos39.erdos_39.R3.H2.R1.H1.lean
  fi
  sha256sum "$file" > "$out/$key-source.sha256"
  printf 'OMA_FC=%q bash tools/check.sh %q %q\n' "$OMA_FC" "$file" "$out/$key-verdict.json" > "$out/$key-command.txt"
  rc=0
  bash tools/check.sh "$file" "$out/$key-verdict.json" > "$out/$key-stdout.log" 2> "$out/$key-stderr.log" || rc=$?
  printf '%s\n' "$rc" > "$out/$key-exit-code.txt"
  cat "$out/$key-stdout.log" "$out/$key-stderr.log"
  test -s "$out/$key-verdict.json" && cat "$out/$key-verdict.json"
  test "$rc" -eq 0
  python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); assert d["verdict"]=="accepted" and d["file"]==sys.argv[2] and not d["errors"]' "$out/$key-verdict.json" "$file"
done
