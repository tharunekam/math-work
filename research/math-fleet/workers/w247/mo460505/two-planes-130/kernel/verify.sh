#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
lean="${LEAN:-lean}"
"$lean" --version
for module in Generic G0 G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 Answer; do
  "$lean" -j1 -M460 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
