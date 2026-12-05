#!/usr/bin/env bash
# Run the unmodified checker. Keep resource counters and its inner compiler status.
set -u
proof=$1
out=$2
metrics() {
  local phase=$1 name
  {
    grep -E '^(MemTotal|MemAvailable|SwapTotal|SwapFree):' /proc/meminfo || true
    grep -E '^oom_kill ' /proc/vmstat || true
    cat /proc/self/cgroup || true
    for name in memory.events memory.events.local memory.peak memory.max memory.swap.max pids.events \
        memory/memory.max_usage_in_bytes memory/memory.limit_in_bytes \
        memory/memory.usage_in_bytes memory/memory.failcnt memory/memory.oom_control; do
      if [[ -r /sys/fs/cgroup/$name ]]; then
        printf '[%s]\n' "$name"
        cat "/sys/fs/cgroup/$name"
      fi
    done
  } >"/out/cgroup-$phase.txt"
}
metrics before
{
  printf 'LEAN_NUM_THREADS=%s\n' "$LEAN_NUM_THREADS"
  ulimit -a
} >/out/process-limits.txt
# Emit only numeric process statuses. Other expanded checker commands stay private.
exec 8> >(sed -nE 's/^\++ (RC|LINT_OK)=([0-9]+)$/\1=\2/p' > /out/inner-exit-statuses.txt)
export BASH_XTRACEFD=8
/usr/bin/time -v -o /out/process-usage.txt bash -x /repo/tools/check.sh "$proof" "$out"
rc=$?
exec 8>&-
metrics after
printf '%s\n' "$rc" >/out/check-wrapper.exit
exit "$rc"
