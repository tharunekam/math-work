#!/usr/bin/env bash
set -euo pipefail
TASK_MO393297_ROOT=/workspace/scratch/764add3cd876/resume-2157/mo393297
TASK_LEAN_RUNTIME=/workspace/scratch/993f2fea07fd/lean-env
TASK_LEAN_MEMORY_MB=${TASK_LEAN_MEMORY_MB:-8192}
TASK_FC="$TASK_LEAN_RUNTIME/formal-conjectures"
TASK_LEAN_PATH="$TASK_MO393297_ROOT/lean-out:$TASK_FC/.lake/build/lib/lean"
for TASK_PACKAGE_PATH in "$TASK_FC"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$TASK_PACKAGE_PATH" ]]; then
    TASK_LEAN_PATH="$TASK_LEAN_PATH:$TASK_PACKAGE_PATH"
  fi
done
cd "$TASK_MO393297_ROOT"
exec flock --shared --nonblock --conflict-exit-code 75 "$TASK_LEAN_RUNTIME/runtime.lock" \
  env LEAN_PATH="$TASK_LEAN_PATH" "$TASK_LEAN_RUNTIME/lean-4.33.1-linux/bin/lean" \
  -j1 -M"$TASK_LEAN_MEMORY_MB" --root="$TASK_MO393297_ROOT" "$@"
