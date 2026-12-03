#!/usr/bin/env bash
set -eu
d=$(cd "$(dirname "$0")" && pwd -P)
exec 9</workspace/scratch/993f2fea07fd/lean-env/runtime.lock
flock --shared --timeout 600 --conflict-exit-code 75 9
timeout --signal=TERM --kill-after=10s 240s "$d/../../lean-runtime/run-lean-readonly" "$d/SignedBlocks.lean"
