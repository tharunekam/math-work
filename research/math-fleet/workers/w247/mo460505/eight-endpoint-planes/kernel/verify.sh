#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
for module in CubeData Case0 Case1 Case2 Case3 Case4 Case5 Case6 Case7 Case8 CubeAnswer; do
 "${LEAN:-lean}" -j1 -M360 -DwarningAsError=true -o "$module.olean" "$module.lean" >"$module.stdout" 2>"$module.stderr"
done
