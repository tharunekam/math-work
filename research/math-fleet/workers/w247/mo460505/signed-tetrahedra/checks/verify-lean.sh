#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
for m in Tetrahedron Parity Flip119 Flip129 Flip130 Flip131 Flip133a Flip133b; do
 "${LEAN:-lean}" -j1 -M350 -DwarningAsError=true -o "$m.olean" "$m.lean"
done
