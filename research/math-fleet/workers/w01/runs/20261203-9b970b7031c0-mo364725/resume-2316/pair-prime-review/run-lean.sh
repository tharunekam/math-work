#!/usr/bin/env bash
set -eu
here=$(cd "$(dirname "$0")" && pwd)
runtime=/workspace/scratch/993f2fea07fd/lean-env
owner=/workspace/scratch/993f2fea07fd/resume-20261203T2156Z/tools/runtime_lock.sh
cd "$here"
exec bash "$owner" shared "$runtime" -- bwrap --ro-bind / / --bind "$here" "$here" --dev-bind /dev /dev --proc /proc --tmpfs /tmp \
  --setenv LEAN_PATH "$here:$(cat "$here/../lean-validation/lean-path.txt")" -- "$runtime/lean-4.33.1-linux/bin/lean" -DautoImplicit=false -DrelaxedAutoImplicit=false -o ApexSlice.olean ApexSlice.lean
