#!/usr/bin/env bash
# One queued kernel check. The first lock waits without running Lean; the inner
# established wrapper acquires its shared lock while this shared lock is held.
set -u
printf 'Waiting for common shared runtime lock at '
date -u '+%Y-%m-%dT%H:%M:%SZ'
exec 9</workspace/scratch/993f2fea07fd/lean-env/runtime.lock
flock --shared --timeout 600 --conflict-exit-code 75 9
coin_lock_status=$?
if [ "$coin_lock_status" -ne 0 ]; then
  printf 'Lock-acquisition exit code: %s\n' "$coin_lock_status"
  exit "$coin_lock_status"
fi
printf 'Acquired shared lock; starting exactly one kernel check at '
date -u '+%Y-%m-%dT%H:%M:%SZ'
timeout --signal=TERM --kill-after=10s 180s \
  /workspace/scratch/254f0766b83a/lean-runtime/run-lean-readonly \
  -Dprofiler=true /workspace/scratch/254f0766b83a/coin/formal/GlobalLengthBound.lean
coin_check_status=$?
printf 'Queued kernel-check exit code: %s\n' "$coin_check_status"
exit "$coin_check_status"
