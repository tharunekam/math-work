#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
mapfile -t modules < modules.txt
if [[ ${1:-} == --project ]]; then
  # Invoke this mode inside "lake env" for the specified Mathlib revision.
  export LEAN_PATH="$here${LEAN_PATH:+:$LEAN_PATH}"
  lean --version | tee toolchain.log
  rg -q 'version 4\.33\.1,' toolchain.log
  for module in "${modules[@]}"; do
    lean -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$module.olean" "$module.lean" > "$module.log" 2>&1
    echo 0 > "$module.exit"
  done
else
  bash build.sh "${modules[@]}"
fi
