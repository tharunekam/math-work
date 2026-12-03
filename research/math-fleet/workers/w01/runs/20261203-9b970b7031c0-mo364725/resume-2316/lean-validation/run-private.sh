#!/usr/bin/env bash
# Run from the private w01 work directory containing a candidate and any desired output files.
set -euo pipefail
base=/workspace/scratch/9b970b7031c0/work/mo364725/resume-2316
runtime=/workspace/scratch/993f2fea07fd/lean-env
wrapper=/workspace/scratch/993f2fea07fd/resume-20261203T2156Z/tools/runtime_lock.sh
work=$(pwd -P)
[[ "$work" == "$base" || "$work" == "$base/"* ]] || { echo 'Expected a working directory within the w01 resume directory.' >&2; exit 2; }
[[ $# -gt 0 ]] || { echo 'Pass the command to execute.' >&2; exit 2; }
exec bash "$wrapper" exclusive "$runtime" -- bwrap --ro-bind / / \
  --bind "$work" "$work" --bind "$base/lean-project" "$base/lean-project" \
  --dev-bind /dev /dev --proc /proc --tmpfs /tmp \
  --setenv GIT_NO_LAZY_FETCH 1 --setenv GIT_TERMINAL_PROMPT 0 \
  --setenv PATH "$runtime/lean-4.33.1-linux/bin:$PATH" \
  --setenv OMA_FC "$base/lean-project" --setenv TMPDIR /tmp \
  --setenv XDG_CACHE_HOME /tmp --setenv MATHLIB_NO_CACHE_ON_UPDATE 1 \
  -- "$@"
