#!/usr/bin/env bash
# Sequential fallback with a smaller import closure and unchanged proof body.
set -u
printf 'Starting focused-import pinned Lean at '
date -u '+%Y-%m-%dT%H:%M:%SZ'
timeout --signal=TERM --kill-after=10s 180s \
  /workspace/scratch/254f0766b83a/lean-runtime/run-lean-readonly \
  -Dprofiler=true /workspace/scratch/254f0766b83a/coin/formal/MaximumPrincipleMinimal.lean &
coin_check_pid=$!
trap 'kill -TERM "$coin_check_pid" 2>/dev/null || true' INT TERM EXIT
while kill -0 "$coin_check_pid" 2>/dev/null; do
  printf 'Process snapshot at '
  date -u '+%Y-%m-%dT%H:%M:%SZ'
  ps -eo pid,ppid,etime,pcpu,stat,wchan:24,comm
  ps -eo comm,args | awk '$1 == "lean" { print }'
  for coin_lean_pid in $(ps -eo pid,comm | awk '$2 == "lean" { print $1 }'); do
    awk '/\.olean/ { n++ } END { print "Mapped olean regions:", n+0 }' \
      "/proc/$coin_lean_pid/maps" 2>/dev/null || true
    awk '{ print "Minor page faults:", $10, "major page faults:", $12 }' \
      "/proc/$coin_lean_pid/stat" 2>/dev/null || true
  done
  sleep 15
done
wait "$coin_check_pid"
coin_check_status=$?
trap - INT TERM EXIT
printf 'Focused-import check exit code: %s\n' "$coin_check_status"
exit "$coin_check_status"
