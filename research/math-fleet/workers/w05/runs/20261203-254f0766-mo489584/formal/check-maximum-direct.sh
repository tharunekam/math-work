#!/usr/bin/env bash
# One bounded pure-Lean check; the called wrapper retains the common lock.
set -u
printf 'Starting direct pinned Lean at '
date -u '+%Y-%m-%dT%H:%M:%SZ'
timeout --signal=TERM --kill-after=10s 300s \
  /workspace/scratch/254f0766b83a/lean-runtime/run-lean-readonly \
  -Dprofiler=true /workspace/scratch/254f0766b83a/coin/formal/MaximumPrincipleStandalone.lean &
coin_check_pid=$!
trap 'kill -TERM "$coin_check_pid" 2>/dev/null || true' INT TERM EXIT
while kill -0 "$coin_check_pid" 2>/dev/null; do
  printf 'Process snapshot at '
  date -u '+%Y-%m-%dT%H:%M:%SZ'
  ps -eo pid,ppid,etime,pcpu,stat,wchan:24,comm
  ps -eo comm,args | awk '$1 == "lean" || $1 == "lake" { print }'
  sleep 15
done
wait "$coin_check_pid"
coin_check_status=$?
trap - INT TERM EXIT
printf 'Direct check exit code: %s\n' "$coin_check_status"
exit "$coin_check_status"
