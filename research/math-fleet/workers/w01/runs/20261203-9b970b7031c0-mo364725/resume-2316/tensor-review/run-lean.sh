#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
rt=/workspace/scratch/993f2fea07fd/lean-env
owner=/workspace/scratch/993f2fea07fd/resume-20261203T2156Z/tools/runtime_lock.sh
deps=$(cat "$here/../lean-validation/lean-path.txt")
cd "$here"
exec bash "$owner" shared "$rt" -- bwrap --ro-bind / / --bind "$here" "$here" --dev-bind /dev /dev --proc /proc --tmpfs /tmp --setenv LEAN_PATH "$here:${deps#*:}" -- "$rt/lean-4.33.1-linux/bin/lean" -DautoImplicit=false -DrelaxedAutoImplicit=false "$@"
