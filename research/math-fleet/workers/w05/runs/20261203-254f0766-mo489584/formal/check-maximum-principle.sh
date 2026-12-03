#!/usr/bin/env bash
# Invoke only through the private run-readonly wrapper, from the FC checkout.
set -u
printf 'Entered read-only sandbox at '
date -u '+%Y-%m-%dT%H:%M:%SZ'
printf 'Starting one bounded Lake/Lean check.\n'
timeout --signal=TERM --kill-after=10s 180s \
  lake env lean /workspace/scratch/254f0766b83a/coin/formal/MaximumPrincipleStandalone.lean &
coin_check_pid=$!
trap 'kill -TERM "$coin_check_pid" 2>/dev/null || true' INT TERM EXIT
while kill -0 "$coin_check_pid" 2>/dev/null; do
  printf 'Process snapshot at '
  date -u '+%Y-%m-%dT%H:%M:%SZ'
  ps -eo pid,ppid,etime,pcpu,stat,wchan:24,comm
  sleep 15
done
wait "$coin_check_pid"
coin_check_status=$?
trap - INT TERM EXIT
printf 'Bounded check exit code: %s\n' "$coin_check_status"
exit "$coin_check_status"
