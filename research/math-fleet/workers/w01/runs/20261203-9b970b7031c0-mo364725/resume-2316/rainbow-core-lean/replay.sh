#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
if [[ ${1:-} == --project ]]; then
  export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
  run_lean=(lean -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false)
else
  run_lean=(bash run-lean.sh)
fi
"${run_lean[@]}" --version > toolchain.log
for module in Arithmetic RainbowCore; do
  "${run_lean[@]}" -o "$module.olean" "$module.lean" > "$module.log" 2>&1
  echo 0 > "$module.exit"
done
for module in Audit KernelReplay; do
  "${run_lean[@]}" "$module.lean" > "$module.log" 2>&1
  echo 0 > "$module.exit"
done
