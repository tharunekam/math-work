#!/usr/bin/env bash
# Replay immutable module revisions in a single initialized Lean environment.
set -euo pipefail
round=$1
top=$GITHUB_WORKSPACE
worker=research/math-fleet/workers/w242/lemmas
out="$top/rounds/$round"
mkdir -p "$out/modules"
cd "$top/work"
revision=$(git rev-parse HEAD)
if (( round > 1 )); then
  previous=$(cat "$top/results/last-module-tree")
  deadline=$((SECONDS + 720))
  while (( SECONDS < deadline )); do
    if git fetch --quiet --depth=1 --filter=blob:none --no-tags origin refs/heads/research/math-fleet/w242; then
      revision=$(git rev-parse FETCH_HEAD)
      if [[ $(git rev-parse "$revision:$worker") != "$previous" ]]; then break; fi
    fi
    sleep 30
  done
  if [[ $(git rev-parse "$revision:$worker") == "$previous" ]]; then
    echo 'No changed module tree during the repair window.' > "$out/result.txt"
    echo 'result=idle' >> "$GITHUB_OUTPUT"
    exit 0
  fi
fi
git rev-parse "$revision:$worker" > "$top/results/last-module-tree"
printf '%s\n' "$revision" > "$out/work.sha"
cp "$top/results/last-module-tree" "$out/module-tree.sha"
git archive "$revision" "$worker" | tar -x --strip-components=5 -C "$out/modules"
export PATH="$RUNNER_TEMP/lean-4.33.1-linux/bin:$PATH"
cd "$top/formal"
export LEAN_PATH="$out/modules:$top/mods:$(lake env printenv LEAN_PATH)"
cd "$out/modules"
sha256sum *.lean > "$out/source.sha256"
modules=(RayPerimeter PlanarSectors RelativeInterior TriangleInterior FacetNonoverlap FacetClassification Hinges FacetPlacement BasePlacement CyclicSides NetDisjoint TetrahedronPlacements DualNet TetrahedronNet)
status=passed
for module in "${modules[@]}"; do
  echo "lean -j1 -o $module.olean $module.lean" | tee -a "$out/command.txt"
  if ! lean -j1 -o "$module.olean" "$module.lean" > "$out/$module.log" 2>&1; then status=failed; fi
  cat "$out/$module.log"
done
if [[ $status == passed ]]; then
  cp "$top/mods/Audit.lean" .
  echo 'lean -j1 Audit.lean' >> "$out/command.txt"
  if ! lean -j1 Audit.lean > "$out/axioms.log" 2>&1; then status=failed; fi
  if grep -Eq 'sorryAx|error:|warning:' "$out"/*.log; then status=failed; fi
fi
rm -rf -- "$out/modules"
echo "$status" | tee "$out/result.txt"
echo "result=$status" >> "$GITHUB_OUTPUT"
