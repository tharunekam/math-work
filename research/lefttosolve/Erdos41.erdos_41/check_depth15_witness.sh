#!/usr/bin/env bash
set -euo pipefail
part=$1
src="$GITHUB_WORKSPACE/work/research/lefttosolve/Erdos41.erdos_41"
stage="$RUNNER_TEMP/w48-depth15-witness"
export PATH="$HOME/.elan/bin:$PATH"
cd "$GITHUB_WORKSPACE/formal"
leanbin=$(elan which lean)
case "$part" in
  core)
    mkdir -p "$stage"
    cp "$src"/{PrefixTransplant,SortedTripleMask,DepthFifteen,SumsetCircuits,ListTripleBridge,StructuralUpstream,DepthFifteenUpstream}.lean "$stage/"
    modules=(PrefixTransplant SortedTripleMask DepthFifteen)
    export LEAN_PATH="$stage"
    ;;
  upstream)
    modules=(SumsetCircuits ListTripleBridge StructuralUpstream DepthFifteenUpstream)
    export LEAN_PATH="$stage:$(lake env printenv LEAN_PATH)"
    ;;
  *) exit 2 ;;
esac
cd "$stage"
{
  "$leanbin" --version || exit $?
  for module in "${modules[@]}"; do
    sha256sum "$module.lean" || exit $?
    echo "lean -j1 -DElab.async=false -o $module.olean $module.lean"
    "$leanbin" -j1 -DElab.async=false -o "$module.olean" "$module.lean" || exit $?
  done
} 2>&1 | tee "$RUNNER_TEMP/depth15-witness-$part.txt"
