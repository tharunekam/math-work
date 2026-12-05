#!/usr/bin/env bash
set -euo pipefail
packet="$GITHUB_WORKSPACE/evidence/research/math-fleet/workers/w50/runs/20261204-erdos132"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
installer="$GITHUB_WORKSPACE/evidence/cleanup/issue84-divisor-density-proof-review/checker/elan-init.sh"
echo "a620ff1641616222c8d37c54845492004bb84d6877cdbc944dd65c1aa685bf53  $installer" | sha256sum -c
bash "$installer" -y --no-modify-path --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
lean --version
git -C "$GITHUB_WORKSPACE/evidence" rev-parse HEAD
mkdir -p "$GITHUB_WORKSPACE/stage"
cd "$GITHUB_WORKSPACE/stage"
export LEAN_PATH="$PWD"
export packet
grade() {
  local module="$1"
  echo "+ lean -j1 -o $module.olean $module.lean"
  sha256sum "$module.lean"
  lean -j1 -o "$module.olean" "$module.lean" > "$module.log" 2>&1 || { cat "$module.log"; return 1; }
  cat "$module.log"
  python "$packet/checks/audit_lean_log.py" "$module.lean" "$module.log"
}
export -f grade
case "$1" in
  foundation)
    cp "$packet/finite/ExtensionCensusCore.lean" "$packet/finite/ChunkFrequency.lean" .
    python "$packet/checks/emit_thirteen_word_bounds.py" "$packet/receipts/thirteen-ten-core-words" .
    grade ExtensionCensusCore
    grade ChunkFrequency
    ;;
  shard)
    index="$2"
    awk -v shard="$index" '(NR-1)%4==shard' blocks.txt > "selected$index.txt"
    xargs -P 2 -n 1 bash -ec 'grade "$1"' _ < "selected$index.txt"
    mkdir "$GITHUB_WORKSPACE/shard"
    while IFS= read -r module; do
      cp "$module.log" "$module".olean* "$GITHUB_WORKSPACE/shard/"
    done < "selected$index.txt"
    ;;
  assemble)
    test "$(wc -l < blocks.txt)" -eq 316
    while IFS= read -r module; do test -s "$module.olean" && test -f "$module.log"; done < blocks.txt
    xargs -P 2 -n 1 bash -ec 'grade "$1"' _ < bands.txt
    grade WordFrequencyCensus
    sha256sum -- *.lean *.olean *.log > SHA256SUMS
    ;;
esac
