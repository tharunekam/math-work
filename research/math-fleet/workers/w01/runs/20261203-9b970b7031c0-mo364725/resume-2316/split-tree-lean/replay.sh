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
"${run_lean[@]}" -o SplitTree.olean SplitTree.lean > SplitTree.log 2>&1
echo 0 > SplitTree.exit
"${run_lean[@]}" Audit.lean > Audit.log 2>&1
echo 0 > Audit.exit
"${run_lean[@]}" KernelReplay.lean > KernelReplay.log 2>&1
echo 0 > KernelReplay.exit
python check_grounding.py > grounding.log
