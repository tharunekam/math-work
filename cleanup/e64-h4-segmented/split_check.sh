#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 PYTHONUTF8=1
root="$PWD"
canonical="$root/canonical"
formal="$root/formal"
receipt="$root/result/h4-split"
mkdir -p "$receipt"
python3 -I "$root/harness/cleanup/e64-h4-segmented/stage_split.py" "$root" | tee "$receipt/source-pins.txt"
cd "$canonical"
parent="reductions/Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.H1.R2.lean"
reduction="reductions/Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.H1.R2.H4.R1.lean"
proof="proofs/Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.H1.R2.H4.R1.H1.lean"
split17="reductions/Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.H1.R2.H4.R1.H3.R1.lean"
split19="reductions/Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.H1.R2.H4.R1.H4.R1.lean"
git add --sparse -- "$parent" "$reduction" "$proof" "$split17" "$split19"
git -c user.name="Math Fleet" -c user.email=math-fleet@users.noreply.github.com commit -m "Stage exact R2 and prospective intermediate split for verification only"
git rev-parse HEAD > "$receipt/staged-commit.txt"
git rev-parse HEAD^{tree} > "$receipt/staged-tree.txt"
printf '%s\n' 3a8dd931a0a69d24259f169da4a17439b0322a72 > "$receipt/canonical-base.txt"
git -C "$formal" rev-parse HEAD > "$receipt/formal-commit.txt"
lean --version > "$receipt/lean-version.txt"
for item in "$split17" "$split19" "$proof"; do
  name=$(basename "$item" .lean)
  python3 -I tools/lint.py "$item" data/catalog.json > "$receipt/$name.lint.json"
  printf '%s\n' "OMA_FC=$formal bash tools/check.sh $item $receipt/$name.verdict.json" > "$receipt/$name.command.txt"
  rc=0
  OMA_FC="$formal" bash tools/check.sh "$item" "$receipt/$name.verdict.json" > "$receipt/$name.log" 2>&1 || rc=$?
  printf '%s\n' "$rc" > "$receipt/$name.exit.txt"
  cat "$receipt/$name.verdict.json"
  test "$rc" -eq 0 || exit "$rc"
done
