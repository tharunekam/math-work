#!/usr/bin/env bash
set -euo pipefail

mode=${1:?supply shard or sharp}
work=${GITHUB_WORKSPACE:-$(git rev-parse --show-toplevel)}
src="$work/research/lefttosolve/Erdos41.erdos_41"
stage=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/rooted21-stage.XXXXXX")
artifacts=${W48_ROOTED_ARTIFACTS:-"$work/rooted21-artifacts"}
mkdir -p "$stage" "$artifacts"

if [[ -n "${W48_LEAN:-}" ]]; then
  leanbin=$W48_LEAN
else
  installer="$work/cleanup/issue84-divisor-density-proof-review/checker/elan-init.sh"
  echo "a620ff1641616222c8d37c54845492004bb84d6877cdbc944dd65c1aa685bf53  $installer" | sha256sum -c
  bash "$installer" -y --no-modify-path --default-toolchain none
  export PATH="$HOME/.elan/bin:$PATH"
  pin=leanprover/lean4:v4.33.1
  elan toolchain install "$pin"
  export ELAN_TOOLCHAIN="$pin"
  leanbin=$(elan which lean)
fi
version=$("$leanbin" --version)
echo "$version"
[[ "$version" == *"4.33.1"* && "$version" == *"819816b2e0a3bf405af45ae5c7af2491d8f5bee6"* ]]
printf 'Source commit %s\n' "${GITHUB_SHA:-$(git -C "$work" rev-parse HEAD)}"
export LEAN_PATH="$stage${W48_PINNED_CORE:+:$W48_PINNED_CORE}"
cd "$stage"

compile() {
  local module="$1"
  cp "$src/$module.lean" .
  sha256sum "$module.lean"
  printf 'Command: %s -j1 -M4200 -o %s.olean %s.lean\n' "$leanbin" "$module" "$module"
  "$leanbin" -j1 -M4200 -o "$module.olean" "$module.lean" 2>&1 | tee "$module.log"
  if grep -Eq 'sorryAx|Lean\.ofReduceBool|warning:|error:' "$module.log"; then
    return 1
  fi
  printf '%s exit status 0\n' "$module"
}

for module in PrefixTransplant FrontierBitset FrontierExactBitset RootedFrontier FrontierSearch FrontierSplitting RootedDepth21Base; do
  compile "$module"
done

case "$mode" in
  shard)
    part=${2:?supply shard number}
    [[ "$part" =~ ^[0-5]$ ]]
    if [[ "$part" == 0 && -f "$src/Rank21Cut2704.lean" ]]; then
      for cut in Rank21Cut2704 Rank21Cut2898 Rank21Cut2926 Rank21Cut2971 Rank21CutRemainder0; do
        compile "$cut"
        cp "$cut".olean* "$cut".ir* "$cut.log" "$artifacts/"
      done
    fi
    for source in "$src"/Rank21Part"$part"Cut*.lean; do
      [[ -f "$source" ]] || continue
      cut=${source##*/}
      cut=${cut%.lean}
      compile "$cut"
      cp "$cut".olean* "$cut".ir* "$cut.log" "$artifacts/"
    done
    module="RootedDepth21Part$part"
    compile "$module"
    cp "$module".olean* "$module".ir* "$module.log" "$artifacts/"
    ;;
  sharp)
    for part in 0 1 2 3 4 5; do
      module="RootedDepth21Part$part"
      test -s "$artifacts/$module.olean"
    done
    cp "$artifacts/"*.olean* "$artifacts/"*.ir* ./
    for module in SortedTripleMask Rooted20To22Upper RootedCubicBridge RootedDepth21Minimax; do
      compile "$module"
    done
    grep -F 'Erdos41.RootedDepth21Lower.sharp' RootedDepth21Minimax.log
    cp RootedDepth21Minimax.log "$artifacts/"
    ;;
  *) exit 2 ;;
esac
