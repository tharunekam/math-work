#!/usr/bin/env bash
set -euo pipefail
directory=$(cd "$(dirname "$0")" && pwd)
family=$(cd "$directory/../.." && pwd)
artifact_dir=$(mktemp -d)
trap 'rm -rf "$artifact_dir"' EXIT
lean_executable=${LEAN_EXECUTABLE:-lean}
export LEAN_PATH="$artifact_dir${LEAN_PATH:+:$LEAN_PATH}"

compile() {
  local source_dir=$1
  local module=$2
  cp "$source_dir/$module.lean" "$artifact_dir/$module.lean"
  (cd "$artifact_dir" && "$lean_executable" -j1 -DElab.async=false -DwarningAsError=true -o "$module.olean" "$module.lean")
}
packed="$family/full-support-census/sharp/exact/kernel-285"
for module in E19Packed E19FastPacked; do
  compile "$packed" "$module"
done
partition="$family/full-support-census/seven-clique-partitions"
for module in ExactPartition SevenEnumerate SevenInput SevenPromotion SevenPrivateSites SevenColumns SevenSelection SevenObserved; do
  compile "$partition" "$module"
done
for module in SevenUniqueOmission E19SupportCapacity E19SevenExisting E19SevenSemantic E19SevenTwelve{0..5} E19SevenTwelve; do
  compile "$directory" "$module"
done
